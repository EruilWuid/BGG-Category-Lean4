"""Elaborate the native Verso Blueprint against a verified BGG and render HTML."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from toolchain import OUT, BLUEPRINT, ROOT, build_verso, lake_env, load, run, save
from verify import digest, require, verified_snapshot

SRC = BLUEPRINT / "BGGBlueprint"
OBJ = BLUEPRINT / ".lake/build/lib/lean/BGGBlueprint"
RENDER = OUT / "verso"
STATE = OUT / "docs"
RECEIPT = STATE / "rendered.json"


def plugin_args(doc):
    """Reuse the plugins that Lake built for the native vbp executable.

    A plain 'lean --run' interprets the Blueprint graph traversals. Using the
    plugin entries from Lake preserves the pinned implementation and the order
    of initialization, without assuming the platform prefix or shared-library suffix.
    """
    for part in doc.get("LEAN_PATH", "").split(os.pathsep):
        if not part:
            continue
        lib = (BLUEPRINT / part).resolve()
        setup = lib.parent.parent / "ir/VersoBlueprint/VbpMain.setup.json"
        if not setup.is_file():
            continue
        result = []
        for obj in load(setup)["plugins"]:
            location = obj["path"] if isinstance(obj, dict) else obj
            path = (BLUEPRINT / location).resolve(strict=True)
            require(path.is_file(), f"Missing generated Lean plugin {path.name}")
            result.append(f"--plugin={path}")
        if result:
            print(f"Using {len(result)} Lake-built documentation plugins.", flush=True)
            return result
    print("No native vbp setup found. Using the Lean interpreter.", flush=True)
    return []


def document_env(doc, formal):
    """Keep the two Lake locks separate while making the formal imports visible."""
    env = doc.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        paths = [doc.get(key, ""), formal.get(key, "")]
        env[key] = os.pathsep.join(filter(None, paths))
    exe = shutil.which("lean", path=env["PATH"])
    require(exe, "Lean executable missing from the Verso Lake environment")
    return exe, env


def hash_data(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


def binary_hash(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for buf in iter(lambda: f.read(1024 * 1024), b""):
            h.update(buf)
    return h.hexdigest()


def source_map():
    files = sorted(SRC.glob("*.lean")) + [
        BLUEPRINT / "BGGBlueprintMain.lean", BLUEPRINT / "lean-toolchain",
        BLUEPRINT / "lake-manifest.json", BLUEPRINT / "lakefile.lean",
        ROOT / "tools/verso.py",
    ]
    return {f.relative_to(ROOT).as_posix(): digest(f) for f in files}


def build_keys():
    """Only reuse .olean files produced from the same transitive document sources."""
    docs = source_map()
    foundation = hash_data([
        verified_snapshot()["inputs"],
        {key: value for key, value in docs.items() if not key.startswith("blueprint/BGGBlueprint/")},
    ])
    deps = {}
    seen = set()

    def visit(name):
        if name in deps:
            return deps[name]
        require(name not in seen, f"Blueprint import cycle through {name}")
        seen.add(name)
        src = SRC / (name + ".lean")
        txt = src.read_text(encoding="utf-8-sig")
        refs = re.findall(r"^import BGGBlueprint\.(\w+)\s*$", txt, re.M)
        imports = {ref: visit(ref) for ref in refs}
        deps[name] = hash_data([foundation, docs[src.relative_to(ROOT).as_posix()], imports])
        return deps[name]

    visit("Blueprint")
    require(set(deps) == {s.stem for s in SRC.glob("*.lean")}, "Unreferenced document module")
    return deps


def record_of(path):
    try:
        return load(path)
    except (OSError, ValueError):
        return {}


def elaborate(names, doc, formal, *, keys=None, force=False):
    """A completed chapter can be reused after interruption, even before rendering."""
    lean, env = document_env(doc, formal)
    plugins = plugin_args(doc)
    OBJ.mkdir(exist_ok=True, parents=True)
    for name in names:
        source = SRC / (name + ".lean")
        obj = OBJ / (name + ".olean")
        state = STATE / (name + ".json")
        if keys is not None and not force and obj.is_file():
            previous = record_of(state)
            if previous.get("key") == keys[name] and previous.get("object") == binary_hash(obj):
                print(f"Reusing checked document {name}", flush=True)
                continue
        run([lean, "--threads=1", "--tstack=65536", *plugins, "-o", obj.relative_to(BLUEPRINT),
             source.relative_to(BLUEPRINT)], cwd=BLUEPRINT, env=env)
        if keys is not None:
            save(state, {"key": keys[name], "object": binary_hash(obj)})


def generate(doc, formal, output):
    lean, env = document_env(doc, formal)
    run([lean, "--threads=1", "--tstack=65536", *plugin_args(doc), "--run", "BGGBlueprintMain.lean",
         "--output", output.resolve(), "--verbose"], cwd=BLUEPRINT, env=env)
    vbp = shutil.which("vbp", path=env["PATH"])
    require(vbp, "vbp not found in the pinned documentation package")
    run([vbp, "check", "--site", output.resolve()], cwd=BLUEPRINT, env=env)
    run([vbp, "query", "--site", output.resolve(), "stats"], cwd=BLUEPRINT, env=env)
    root = output / "html-multi"
    require((root / "index.html").is_file(), "Missing native HTML entry point")
    return root


def rendered_files(root):
    return {p.relative_to(root).as_posix(): binary_hash(p) for p in sorted(root.rglob("*")) if p.is_file()}


def checked_render():
    """Verify provenance before using a cached website with freshly edited presentation assets."""
    report = load(RECEIPT)
    require(report["key"] == build_keys()["Blueprint"], "Rebuild the edited Blueprint first")
    root = (OUT / report["folder"]).resolve(strict=True)
    require(root.is_relative_to(RENDER.resolve()) and root.name == "html-multi", "Invalid render folder")
    require(report["files"] == rendered_files(root), "Native Verso output has changed. Rebuild it.")
    return root


def compile_book(*, force=False):
    pin = lambda folder: (folder / "lean-toolchain").read_text(encoding="utf-8").strip()
    require(pin(ROOT) == pin(BLUEPRINT), "Toolchain mismatch between the Lean library and Verso")
    keys = build_keys()
    override = build_verso()
    formal = lake_env()
    doc = lake_env(BLUEPRINT, override)
    elaborate(list(keys), doc, formal, keys=keys, force=force)
    # A new empty directory prevents stale HTML surviving a chapter rename.
    RENDER.mkdir(exist_ok=True, parents=True)
    output = Path(tempfile.mkdtemp(prefix="book-", dir=RENDER))
    root = generate(doc, formal, output)
    require(keys == build_keys(), "Library or document changed during the Verso build")
    save(RECEIPT, {"key": keys["Blueprint"], "folder": root.relative_to(OUT).as_posix(),
                   "files": rendered_files(root)})
    return root


if __name__ == "__main__":
    print(compile_book())
