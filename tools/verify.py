"""Build the formal library, audit imported constants and export the public API."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import re
from pathlib import Path

from toolchain import OUT, ROOT, lake, load, save, write

REPORTS = OUT / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def project_files():
    return [ROOT / "BGG.lean", *sorted((ROOT / "BGG").rglob("*.lean"))]


def digest(path):
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def fingerprints():
    inputs = project_files() + [ROOT / name for name in (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "tools/Export.lean",
        "tools/verify.py", "tools/toolchain.py",
    )]
    return {f.relative_to(ROOT).as_posix(): digest(f) for f in inputs}


def proof_code(text):
    """Mask nested comments and strings while preserving source line numbers."""
    out = list(text)
    i = depth = 0
    string = False
    while i < len(text):
        n = 1
        if depth:
            if text.startswith("/-", i):
                depth += 1
                n = 2
            elif text.startswith("-/", i):
                depth -= 1
                n = 2
        elif string:
            if text[i] == "\\":
                n = 2
            elif text[i] == '"':
                string = False
        elif text.startswith("/-", i):
            depth = 1
            n = 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            n = (len(text) if end < 0 else end) - i
        elif text[i] == '"':
            string = True
        else:
            i += 1
            continue
        out[i:i+n] = ["\n" if c == "\n" else " " for c in text[i:i+n]]
        i += n
    require(not depth and not string, "Unterminated comment or string")
    return "".join(out)


def check_sources():
    imports = set()
    for path in project_files():
        code = proof_code(path.read_text(encoding="utf-8-sig"))
        hits = list(re.finditer(r"\b(?:sorry|admit|sorryAx|axiom)\b", code))
        if hits:
            hit = hits[0]
            line = code[:hit.start()].count("\n") + 1
            raise ValueError(f"{path}:{line} contains {hit[0]}")
        imports.update(re.findall(r"(?m)^\s*(?:(?:public|meta) )*import (Mathlib(?:\.[\w']+)*)", code))
    print(f"Checked {len(project_files())} Lean sources for proof placeholders and added axioms.")
    return sorted(imports)


def read_jsonl(path):
    with path.open(encoding="utf-8") as f:
        return [json.loads(line) for line in f if line.strip()]


def read_export():
    ms = read_jsonl(REPORTS / "modules.jsonl")
    entries = read_jsonl(REPORTS / "api.jsonl")
    modules = {m["module"]: m for m in ms}
    decls = {a["name"]: a for a in entries}
    require(len(decls) == len(entries), "Duplicate declaration in compiler export")
    require(len(modules) == len(ms), "Duplicate module in compiler export")
    expected = {".".join(path.relative_to(ROOT).with_suffix("").parts) for path in project_files()}
    require(set(modules) == expected, f"Module closure mismatch {set(modules) ^ expected}")
    counts = Counter(a["module"] for a in entries)
    sizes = {}
    closure = set()
    todo = ["BGG"]
    while todo:
        name = todo.pop()
        if name in closure:
            continue
        closure.add(name)
        todo.extend(m for m in modules[name]["imports"] if m.startswith("BGG."))
    require(closure == expected, "The umbrella does not import every module")
    for name, m in modules.items():
        require(counts[name] == m["declarations"], f"Wrong declaration count for {name}")
        require(name == "BGG" or counts[name], f"No declaration found in {name}")
        path = ROOT / (name.replace(".", "/") + ".lean")
        sizes[name] = len(path.read_text(encoding="utf-8-sig").splitlines())
    for name, a in decls.items():
        require(set(a["axioms"]) <= ALLOWED, f"Unexpected axiom for {name}")
        require(0 < a["start"] <= a["line"] <= a["end"] <= sizes[a["module"]],
                f"Invalid Lean range for {name}")
        require(a["type"].strip(), f"No signature for {name}")
    return modules, decls


def audit(*, cache=False):
    first = fingerprints()
    imports = check_sources()
    if cache:
        # Restrict cache requests to the actual mathlib imports of this checkout.
        lake("exe", "cache", "get", *imports)
    lake("build", "BGG")
    version = lake("env", "lean", "--version", capture=True).strip().splitlines()[-1]
    pin = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":")[-1].removeprefix("v")
    require(pin in version, f"Expected {pin}, got {version}")
    lake("env", "lean", "--threads=1", "--tstack=65536", "tools/Export.lean")
    modules, decls = read_export()
    require(first == fingerprints(), "Sources changed while the audit was running")
    manifest = load(ROOT / "lake-manifest.json")
    snapshot = {
        "toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "mathlib": next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"),
        "modules": len(modules) - 1,
        "umbrella": "BGG",
        "constantEntriesChecked": sum(m["constants"] for m in modules.values()),
        "indexedDeclarations": len(decls),
        "kinds": dict(sorted(Counter(a["kind"] for a in decls.values()).items())),
        "allowedAxioms": sorted(ALLOWED),
        "placeholders": 0,
        "scope": "Every Lean module in BGG and the BGG entry point. The axiom pass includes compiler-generated and private constants. The index covers distinct non-internal BGG names with a source range.",
        "inputs": first,
    }
    save(REPORTS / "proof-check.json", snapshot)
    print(json.dumps({k: v for k, v in snapshot.items() if k != "inputs"}, indent=2))
    print(version)
    return snapshot


def verified_snapshot():
    snap = load(REPORTS / "proof-check.json")
    require(snap["inputs"] == fingerprints(), "Run tools/verify.py after changing the library or its audit.")
    return snap


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="Request the relevant mathlib cache before building.")
    parser.add_argument("--source-only", action="store_true", help="Only run the supplementary source scan.")
    args = parser.parse_args()
    if args.source_only:
        check_sources()
    else:
        audit(cache=args.cache)
