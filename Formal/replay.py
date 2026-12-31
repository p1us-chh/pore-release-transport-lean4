"""Recheck the locked Lean targets, their kernels and their exact experiments.

Each selected target builds its local imports. Auxiliary imports are tracked
separately. Only primary targets run the standalone guard and experiments.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
PROJECTS = ROOT / "projects"
INDEX = json.loads((ROOT / "INDEX.json").read_text(encoding="utf-8"))
MODULES = {m["name"]: m for m in INDEX["modules"]}
AUX = {m["name"]: m for m in INDEX["dependencies"]}
ALL = {**AUX, **MODULES}
AX = ["propext", "Classical.choice", "Quot.sound"]
ENV = {k: v for k, v in os.environ.items()
       if k not in {"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTIONS", "LEAN_ARGS"}}
ENV["PYTHONUTF8"] = "1"
ENV.setdefault("LEAN_NUM_THREADS", "3")

def hashbytes(data):
    return hashlib.sha256(data).hexdigest()

def require(condition, reason):
    if not condition:
        raise SystemExit(reason)

def run(p, *cmd):
    print(f"[{p.name}]", *cmd, flush=True)
    proc = subprocess.run(cmd, cwd=p, env=ENV, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    print(proc.stdout, end="", flush=True)
    require(proc.returncode == 0, f"{p.name} failed with exit code {proc.returncode}")
    return proc.stdout

def integrity():
    paths = {}
    for line in (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        require(name not in paths, "Repeated checksum")
        f = ROOT / name
        require(f.resolve().is_relative_to(ROOT), "Unexpected member " + name)
        require(f.is_file() and hashbytes(f.read_bytes()) == expected, "Bad checksum for " + name)
        paths[name] = expected
    require(len(MODULES) == len(INDEX["modules"]) == 10, "Incomplete module index")
    require(len(AUX) == len(INDEX["dependencies"]) == 0, "Dependency inventory")
    require(len(ALL) == 10, "Overlapping or missing targets")
    for name, entry in ALL.items():
        p = PROJECTS / entry["project"]
        guard = (p / "scripts/lottery_guard.py").read_bytes().replace(b"\r\n", b"\n")
        require(hashbytes(guard) == INDEX["guard_lf"], "Unexpected guard in " + p.name)
        data = json.loads((p / "locks" / (name + ".lock.json")).read_bytes())
        require(data["problem"] == name and data["allow_benchmark"] is False, "Bad lock")
        wanted = {"lean-toolchain", "lakefile.toml"} | {
            f"lean/{name}/{t}" for t in
            ("NOVELTY_CHECK.md", "Defs.lean", "Target.lean", "Verify.lean", "SanityCheck.lean")}
        require(set(data["files"]) == wanted, "Bad lock inventory for " + name)
        for rel, item in data["files"].items():
            raw = (p / rel).read_bytes()
            require(raw == item["content"].encode("utf-8") and
                    hashbytes(raw) == item["sha256"], "Locked bytes differ for " + rel)
        proof = (p / "lean" / name / "Proof.lean").read_bytes()
        require(hashbytes(proof) == entry["proof_sha256"], "Proof mismatch for " + name)
        require(len(proof.splitlines()) == entry["proof_lines"], "Line count for " + name)
    # Every local dependency is itself the submitted, separately checked proof.
    for p in PROJECTS.iterdir():
        if not p.is_dir():
            continue
        for q in (p / "lean").iterdir():
            if not q.is_dir():
                continue
            original = PROJECTS / ALL[q.name]["project"] / "lean" / q.name
            for f in q.glob("*.lean"):
                require(f.read_bytes() == (original/f.name).read_bytes(),
                        "Dependency mismatch for " + q.name + "/" + f.name)
    print(f"Integrity OK for {len(paths)} files, {len(MODULES)} targets and {len(AUX)} dependency locks and all local dependencies.", flush=True)

def use_packages(p, directory):
    """Link only the common Lake dependency directory. No project build is reused."""
    directory = directory.resolve(strict=True)
    require((directory / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file(),
            "Provide the packages directory of a built, pinned Mathlib v4.36.0 checkout")
    target = p / ".lake/packages"
    target.parent.mkdir(exist_ok=True)
    if os.path.lexists(target):
        require(target.resolve() == directory, "Another packages directory exists in " + p.name)
    elif os.name == "nt":
        run(p, "powershell", "-NoProfile", "-NonInteractive", "-Command",
            "$ErrorActionPreference='Stop'; $null=New-Item -ItemType Junction "
            "-Path '.lake\\packages' -Target '" + str(directory).replace("'", "''") + "'")
    else:
        target.symlink_to(directory, target_is_directory=True)
    require(target.resolve() == directory, "Cannot share package cache")

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--integrity-only", action="store_true")
    mode.add_argument("--experiments-only", action="store_true")
    mode.add_argument("--lean-only", action="store_true")
    ap.add_argument("--only", choices=sorted(MODULES), action="append")
    cache = ap.add_mutually_exclusive_group()
    cache.add_argument("--packages", type=Path, help="Reuse a pinned Lake packages directory")
    cache.add_argument("--cache", action="store_true", help="Fetch the pinned Mathlib cache with Lake")
    args = ap.parse_args()
    integrity()
    if args.integrity_only:
        return
    require(__debug__, "Use Python without -O or -OO")
    projects, done = set(), 0
    for name, item in MODULES.items():
        if args.only and name not in args.only:
            continue
        start = time.monotonic()
        p = PROJECTS / item["project"]
        if not args.experiments_only:
            if p not in projects:
                projects.add(p)
                require("version 4.36.0," in run(p, "lean", "--version"), "Wrong Lean version")
                if args.packages:
                    use_packages(p, args.packages)
                if args.cache:
                    if len(projects) == 1:
                        run(p, "lake", "exe", "cache", "get")
                        common = p / ".lake/packages"
                    else:
                        use_packages(p, common)
                require((p / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean").is_file(),
                        "Supply --cache or --packages for a fresh extraction")
            # Build the local proof and its dependencies before the guard's
            # time-limited verification. The guard, locks and kernel replay are unchanged.
            run(p, "lake", "build", name + ".Proof")
            report = run(p, sys.executable, "-X", "utf8", "scripts/lottery_guard.py", "verify", name)
            require(report.count("[PASS]") == 5 and "[FAIL]" not in report and
                    ("': " + repr(AX)) in report.replace(chr(96), "'"),
                    "Unexpected guard or axiom report for " + name)
            kernel = run(p, "lake", "env", "leanchecker", "-v", name + ".Proof")
            require(("replaying " + name + ".Proof") in kernel, "No kernel replay for " + name)
        if not args.lean_only:
            run(p, sys.executable, "-I", "-X", "utf8", "lean/" + name + "/explore.py")
        done += 1
        print(f"COMPLETED {name} in {time.monotonic()-start:.1f} seconds", flush=True)
    integrity()
    print("Completed", done, "modules.", flush=True)

if __name__ == "__main__":
    main()
