"""Resolve Lean and the two independent Lake environments used by this project."""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BLUEPRINT = ROOT / "blueprint"
OUT = ROOT / "_build"


def run(cmd, *, cwd=ROOT, env=None, capture=False):
    """Stop at the first failure. Never invoke a shell or parse Lean diagnostics as commands."""
    print("+", *map(str, cmd), flush=True)
    return subprocess.run(
        list(map(str, cmd)), check=True, cwd=cwd, env=env, encoding="utf-8",
        stdout=subprocess.PIPE if capture else None,
    ).stdout


def load(path):
    return json.loads(Path(path).read_text(encoding="utf-8-sig"))


def write(path, text):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text.rstrip() + "\n", encoding="utf-8", newline="\n")


def save(path, data):
    write(path, json.dumps(data, ensure_ascii=False, indent=2))


def clean_env():
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    env.setdefault("LEAN_NUM_THREADS", "3")
    env["PYTHONUTF8"] = "1"
    return env


def cache_override(folder):
    # A local path override is useful on air-gapped hosts. Never commit it.
    key = "BGG_VERSO_PACKAGES" if folder == BLUEPRINT else "BGG_PACKAGES"
    return Path(os.environ[key]).resolve(strict=True) if os.environ.get(key) else None


def lake(*args, folder=ROOT, env=None, override=None, capture=False):
    env = clean_env() if env is None else env
    exe = os.environ.get("BGG_LAKE", "lake")
    packages = override or cache_override(folder)
    options = [f"--packages={packages}"] if packages else []
    return run([exe, *options, *args], cwd=folder, env=env, capture=capture)


def lake_env(folder=ROOT, override=None):
    query = "import json,os; print(json.dumps(dict(os.environ)))"
    answer = lake("env", sys.executable, "-c", query, folder=folder,
                  override=override, capture=True)
    return json.loads(answer.strip().splitlines()[-1])


def verso_packages():
    """Compile the pinned MD4Lean C wrapper on Windows in a private path package."""
    base = cache_override(BLUEPRINT)
    if os.name != "nt":
        return base
    if not base:
        lake_env(BLUEPRINT)  # Materialize the locked repositories before copying the wrapper.
    spec = load(base) if base else {"version": "1.3.0", "packages": []}
    pkgs = spec["packages"]
    src = BLUEPRINT / ".lake/packages/MD4Lean"
    for package in pkgs:
        if package["name"] == "MD4Lean":
            src = Path(package["dir"])
    dst = BLUEPRINT / ".lake/md4lean-windows"
    if not dst.is_dir():
        shutil.copytree(src, dst, ignore=shutil.ignore_patterns(".git", ".lake"))
    original = (src / "lakefile.lean").read_text(encoding="utf-8-sig")
    before = 'if Platform.isWindows then\n      let flags := #["-I", (← getLeanIncludeDir).toString,'
    after = 'if Platform.isWindows then\n      let flags := #["-D__FLOAT_H", "-DLEAN_EXPORTING", "-I", (← getLeanIncludeDir).toString,'
    if original.count(before) != 1 and after not in original:
        raise ValueError("Unexpected MD4Lean configuration. Check the pinned version.")
    patched = original.replace(before, after)
    cfg = dst / "lakefile.lean"
    if cfg.read_text(encoding="utf-8-sig") != patched:
        write(cfg, patched)
    spec["packages"] = [p for p in pkgs if p["name"] != "MD4Lean"] + [{
        "name": "MD4Lean", "type": "path", "dir": str(dst), "inherited": True,
        "configFile": "lakefile.lean", "manifestFile": "lake-manifest.json",
    }]
    result = BLUEPRINT / ".lake/windows-packages.json"
    save(result, spec)
    return result


def build_verso():
    override = verso_packages()
    lake("build", "vbp", "VersoBlueprint", folder=BLUEPRINT, override=override)
    return override


if __name__ == "__main__":
    build_verso()
