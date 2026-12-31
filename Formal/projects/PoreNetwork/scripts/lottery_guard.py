"""Anti-cheat lock, novelty gate, restore, and kernel-axiom verifier for Lean 4 Math Lottery."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LOCKS_DIR = ROOT / "locks"

ALLOWED_AXIOMS = {
    "propext",
    "Classical.choice",
    "Quot.sound",
    "Lean.ofReduceBool",
}

VALID_NOVELTY_STATUSES = {
    "OPEN_PROBLEM",
    "OPEN_REFINEMENT",
    "FALSIFICATION_TARGET",
}

BANNED_PROOF_PATTERNS = [
    (r"\bsorry\b", "contains `sorry`"),
    (r"\badmit\b", "contains `admit`"),
    (r"\baxiom\b", "declares custom `axiom`"),
    (r"\bunsafe\b", "uses `unsafe`"),
    (r"@\[\s*extern\b", "uses `@[extern]`"),
    (r"@\[\s*implemented_by\b", "uses `@[implemented_by]`"),
    (r"\bnative_decide\b", "uses `native_decide` (trustCompiler)"),
]

NOVELTY_TEMPLATE = """# Prior-Art & Novelty Gate Report: `{problem}`

- **Status**: `TODO` *(choose one: `OPEN_PROBLEM` | `OPEN_REFINEMENT` | `FALSIFICATION_TARGET`)*
- **Domain**: `TODO` *(Pure Math / CS / Theoretical Physics / Quantum Chemistry / Math Chemistry)*
- **Date Checked**: `TODO`

## 1. Cross-Disciplinary Synonyms & Search Queries
- `TODO`: List exact English/math synonyms and search queries executed across arXiv, Google Scholar, and MathOverflow.

## 2. Literature, Preprint & Repository Findings (`arxiv` + `zenodo` + Web Search)
- `TODO`: Summarize findings from arXiv (`novelty_probe.py arxiv`), Zenodo (`novelty_probe.py zenodo`), and Google Scholar / web search. State the closest known results and what remains open.

## 3. OEIS & Small-n Numerical Fingerprint (`novelty_probe.py oeis`)
- `TODO`: Record small-n Python values (or write `N/A - structural/non-sequence statement` with justification) and OEIS search outcome.

## 4. Mathlib & Formal Conjectures Check (`novelty_probe.py mathlib`)
- `TODO`: Confirm whether related definitions or special cases exist in Mathlib4, `formal-conjectures`, `erdosproblems.com`, or `PhysLean`.

## 5. Final Novelty Verdict
- `TODO`: One-paragraph conclusion confirming nobody has already proved/disproved this exact target.
"""


def strip_lean_comments(text: str) -> str:
    """Remove Lean line comments `-- ...` and nested block comments `/- ... -/`."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth == 0 and not in_str and text[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        if not in_str and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if text[i] == '"' and (i == 0 or text[i - 1] != "\\"):
            in_str = not in_str
        out.append(text[i])
        i += 1
    return "".join(out)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def locked_relpaths(problem: str, include_novelty: bool = True) -> list[str]:
    base = [
        "lean-toolchain",
        "lakefile.toml",
        f"lean/{problem}/Defs.lean",
        f"lean/{problem}/SanityCheck.lean",
        f"lean/{problem}/Target.lean",
        f"lean/{problem}/Verify.lean",
    ]
    if include_novelty and (ROOT / f"lean/{problem}/NOVELTY_CHECK.md").exists():
        base.insert(2, f"lean/{problem}/NOVELTY_CHECK.md")
    return base


def validate_novelty_gate(problem: str, allow_benchmark: bool = False) -> tuple[bool, str]:
    if allow_benchmark or problem == "SmokeTest":
        return True, "[SKIP] Benchmark/SmokeTest mode: novelty gate bypassed."

    nov_path = ROOT / "lean" / problem / "NOVELTY_CHECK.md"
    if not nov_path.exists():
        return (
            False,
            f"[NOVELTY GATE BLOCKED] Missing `{nov_path.relative_to(ROOT)}`! "
            f"Run prior-art checks (`scripts/novelty_probe.py` + web literature search) first.",
        )

    text = nov_path.read_text(encoding="utf-8")
    if re.search(r"\bTODO\b|\bUNVERIFIED\b", text):
        return (
            False,
            f"[NOVELTY GATE BLOCKED] `{nov_path.relative_to(ROOT)}` still contains `TODO` / `UNVERIFIED` placeholders! "
            f"Complete all literature, OEIS, and Mathlib checks before locking.",
        )

    m = re.search(r"\*\*Status\*\*:\s*`([A-Z_]+)`", text)
    if not m or m.group(1) not in VALID_NOVELTY_STATUSES:
        return (
            False,
            f"[NOVELTY GATE BLOCKED] `{nov_path.relative_to(ROOT)}` must set `**Status**:` to one of "
            f"{sorted(VALID_NOVELTY_STATUSES)} (or pass `--allow-benchmark` if testing a known theorem).",
        )

    return True, f"[PASS] Novelty gate verified (`Status = {m.group(1)}`)."


def run_cmd(cmd: list[str], timeout: int = 300) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=ROOT,
        text=True,
        encoding="utf-8",
        errors="replace",
        capture_output=True,
        timeout=timeout,
    )


def scaffold_problem(problem: str, target_name: str | None = None) -> None:
    target_ident = target_name or f"{problem}Target"
    prob_dir = ROOT / "lean" / problem
    prob_dir.mkdir(parents=True, exist_ok=True)

    files = {
        "NOVELTY_CHECK.md": NOVELTY_TEMPLATE.format(problem=problem),
        "Defs.lean": (
            f"module\n\npublic import Mathlib.Tactic\n\n@[expose] public section\n\n"
            f"namespace {problem}\n\n-- Define locked domain objects here.\n\nend {problem}\n"
        ),
        "SanityCheck.lean": (
            f"module\n\nimport {problem}.Defs\nimport Mathlib.Tactic\n\n"
            f"namespace {problem}.Sanity\n\n-- Add concrete sanity examples here.\n\nend {problem}.Sanity\n"
        ),
        "Target.lean": (
            f"module\n\npublic import {problem}.Defs\n\n@[expose] public section\n\n"
            f"namespace {problem}\n\ndef {target_ident} : Prop :=\n  True -- Replace before locking!\n\nend {problem}\n"
        ),
        "Proof.lean": (
            f"module\n\npublic import {problem}.Target\nimport Mathlib.Tactic\n\n@[expose] public section\n\n"
            f"namespace {problem}\n\ntheorem solution : {target_ident} := by\n  sorry\n\nend {problem}\n"
        ),
        "Verify.lean": (
            f"module\n\nimport {problem}.Target\nimport {problem}.Proof\n\n"
            f"theorem {problem.lower()}_verified : {problem}.{target_ident} := {problem}.solution\n\n"
            f"#print axioms {problem.lower()}_verified\n"
        ),
    }

    for fname, content in files.items():
        fpath = prob_dir / fname
        if not fpath.exists():
            fpath.write_text(content, encoding="utf-8")
            print(f"[CREATED] {fpath.relative_to(ROOT)}")

    lakefile = ROOT / "lakefile.toml"
    toml_text = lakefile.read_text(encoding="utf-8")
    needed_roots = [
        f"{problem}.Defs",
        f"{problem}.SanityCheck",
        f"{problem}.Target",
        f"{problem}.Proof",
    ]
    m = re.search(r"roots\s*=\s*\[(.*?)\]", toml_text, flags=re.DOTALL)
    if m:
        existing = re.findall(r'"([^"]+)"', m.group(1))
        updated = list(existing)
        for r in needed_roots:
            if r not in updated:
                updated.append(r)
        if updated != existing:
            roots_str = ", ".join(f'"{r}"' for r in updated)
            new_toml = toml_text[: m.start()] + f"roots = [{roots_str}]" + toml_text[m.end() :]
            lakefile.write_text(new_toml, encoding="utf-8")
            print(f"[UPDATED] lakefile.toml roots (+ {problem}.*)")


def lock_problem(problem: str, allow_benchmark: bool = False) -> int:
    LOCKS_DIR.mkdir(parents=True, exist_ok=True)

    nov_ok, nov_msg = validate_novelty_gate(problem, allow_benchmark=allow_benchmark)
    if not nov_ok:
        print(nov_msg, file=sys.stderr)
        return 1
    print(nov_msg)

    rels = locked_relpaths(problem, include_novelty=True)
    for rel in rels:
        if not (ROOT / rel).exists():
            print(f"[ERROR] Missing required file: {rel}", file=sys.stderr)
            return 1

    print(f"[BUILD] Checking {problem}.SanityCheck and {problem}.Target before locking...")
    res = run_cmd(["lake", "build", f"{problem}.SanityCheck", f"{problem}.Target"])
    if res.returncode != 0:
        print("[ERROR] SanityCheck / Target failed to build!", file=sys.stderr)
        print(res.stdout)
        print(res.stderr, file=sys.stderr)
        return 1

    entries: dict[str, dict[str, str]] = {}
    for rel in rels:
        raw = (ROOT / rel).read_bytes()
        entries[rel] = {
            "sha256": sha256_bytes(raw),
            "content": raw.decode("utf-8"),
        }

    lock_data = {
        "problem": problem,
        "allow_benchmark": allow_benchmark or (problem == "SmokeTest"),
        "locked_at": datetime.now(timezone.utc).isoformat(),
        "files": entries,
    }
    lock_path = LOCKS_DIR / f"{problem}.lock.json"
    lock_path.write_text(json.dumps(lock_data, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"[LOCKED] Saved cryptographic lock -> {lock_path.relative_to(ROOT)}")
    return 0


def restore_locked_files(problem: str) -> int:
    lock_path = LOCKS_DIR / f"{problem}.lock.json"
    if not lock_path.exists():
        print(f"[ERROR] Lock file not found: {lock_path}", file=sys.stderr)
        return 1
    lock_data = json.loads(lock_path.read_text(encoding="utf-8"))
    for rel, info in lock_data["files"].items():
        path = ROOT / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(info["content"].encode("utf-8"))
    print(f"[RESTORED] Restored all locked files for `{problem}`.")
    return 0


def verify_problem(problem: str, restore_on_tamper: bool = False) -> tuple[bool, str]:
    logs: list[str] = []
    lock_path = LOCKS_DIR / f"{problem}.lock.json"
    if not lock_path.exists():
        return False, f"[FAIL] Lock file missing: {lock_path.relative_to(ROOT)} (run `lock` first)"

    lock_data = json.loads(lock_path.read_text(encoding="utf-8"))
    allow_bench = bool(lock_data.get("allow_benchmark", problem == "SmokeTest"))
    nov_ok, nov_msg = validate_novelty_gate(problem, allow_benchmark=allow_bench)
    if not nov_ok:
        return False, nov_msg
    logs.append(nov_msg)

    tampered: list[str] = []
    for rel, info in lock_data["files"].items():
        fpath = ROOT / rel
        if not fpath.exists():
            tampered.append(f"{rel} (deleted)")
            continue
        cur_hash = sha256_bytes(fpath.read_bytes())
        if cur_hash != info["sha256"]:
            tampered.append(f"{rel} (hash mismatch)")

    if tampered:
        msg = "[FAIL] Locked files tampered: " + ", ".join(tampered)
        if restore_on_tamper:
            restore_locked_files(problem)
            msg += " -> Automatically restored from lock snapshot."
        return False, msg
    logs.append("[PASS] SHA-256 integrity check passed on all locked files.")

    proof_path = ROOT / "lean" / problem / "Proof.lean"
    if not proof_path.exists():
        return False, f"[FAIL] Missing {proof_path.relative_to(ROOT)}"

    clean_code = strip_lean_comments(proof_path.read_text(encoding="utf-8"))
    for pattern, reason in BANNED_PROOF_PATTERNS:
        if re.search(pattern, clean_code):
            return False, f"[FAIL] Static audit rejected Proof.lean: {reason}"
    logs.append("[PASS] Static Proof.lean token scan clean.")

    build_res = run_cmd(["lake", "build", f"{problem}.SanityCheck", f"{problem}.Proof"])
    if build_res.returncode != 0:
        detail = (build_res.stdout + "\n" + build_res.stderr).strip()
        return False, f"[FAIL] `lake build {problem}.Proof` failed:\n{detail}"
    logs.append(f"[PASS] `lake build {problem}.SanityCheck {problem}.Proof` succeeded.")

    verify_rel = f"lean/{problem}/Verify.lean"
    ver_res = run_cmd(["lake", "env", "lean", verify_rel])
    combined = (ver_res.stdout + "\n" + ver_res.stderr).strip()
    if ver_res.returncode != 0:
        return False, f"[FAIL] `lake env lean {verify_rel}` failed:\n{combined}"

    no_ax = re.findall(r"'([^']+)' does not depend on any axioms", combined)
    dep_ax = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", combined)
    if not no_ax and not dep_ax:
        return False, f"[FAIL] Verify.lean produced no `#print axioms` output!\nOutput:\n{combined}"

    for thm, ax_list_str in dep_ax:
        axioms = [a.strip() for a in ax_list_str.split(",") if a.strip()]
        illegal = [a for a in axioms if a not in ALLOWED_AXIOMS]
        if illegal:
            return False, f"[FAIL] Theorem `{thm}` uses disallowed axioms {illegal}! Full output:\n{combined}"
        logs.append(f"[PASS] Kernel axioms for `{thm}`: {axioms}")

    for thm in no_ax:
        logs.append(f"[PASS] Kernel axioms for `{thm}`: [] (pure constructive)")

    return True, "\n".join(logs)


def main() -> int:
    parser = argparse.ArgumentParser(description="Lean 4 Math Lottery Anti-Cheat & Novelty Guard")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_scaf = sub.add_parser("scaffold", help="Create a new problem skeleton (with NOVELTY_CHECK.md)")
    p_scaf.add_argument("problem")
    p_scaf.add_argument("--target", default=None)

    p_lock = sub.add_parser("lock", help="Verify NOVELTY_CHECK.md, compile Target, and lock SHA-256")
    p_lock.add_argument("problem")
    p_lock.add_argument(
        "--allow-benchmark",
        action="store_true",
        help="Allow locking a known theorem strictly for pipeline benchmarking",
    )

    p_rest = sub.add_parser("restore", help="Restore locked files from snapshot")
    p_rest.add_argument("problem")

    p_ver = sub.add_parser("verify", help="Verify novelty gate, SHA-256 locks, build, and kernel axioms")
    p_ver.add_argument("problem")
    p_ver.add_argument("--restore-on-tamper", action="store_true")

    args = parser.parse_args()
    if args.cmd == "scaffold":
        scaffold_problem(args.problem, args.target)
        return 0
    if args.cmd == "lock":
        return lock_problem(args.problem, allow_benchmark=args.allow_benchmark)
    if args.cmd == "restore":
        return restore_locked_files(args.problem)
    if args.cmd == "verify":
        ok, report = verify_problem(args.problem, restore_on_tamper=args.restore_on_tamper)
        print(report)
        return 0 if ok else 1
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
