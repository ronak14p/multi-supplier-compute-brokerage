#!/usr/bin/env python3
"""
Automated Lean 4 formalization audit for ComputeBrokerageSla.

Checks:
1. Scans executable Lean source in every *.lean file (after stripping line and nested
   block comments) for forbidden tokens (sorry, admit, axiom, native_decide,
   unsafe, partial, opaque, @[extern]) and linter suppressions.
2. Runs `nice -n 15 lake build` and asserts exit code 0 with zero compiler warnings.
3. Extracts every `theorem` and `lemma` declaration across all modules, queries
   `#print axioms` via `nice -n 15 lake env lean --stdin`, writes `lean_check.log`,
   and verifies that every proof depends only on standard Lean axioms
   {propext, Classical.choice, Quot.sound}.
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\baxiom\b", "axiom"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bpartial\b", "partial"),
    (r"\bopaque\b", "opaque"),
    (r"@\[extern", "@[extern]"),
    (r"linter\.unusedVariables\s+false", "linter suppression"),
]


def strip_lean_comments(source: str) -> str:
    """Remove block comments (including nested /- ... -/) and line comments (-- ...)."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    while i < n:
        if i + 1 < n and source[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and i + 1 < n and source[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0 and i + 1 < n and source[i : i + 2] == "--":
            while i < n and source[i] != "\n":
                i += 1
        else:
            if depth == 0:
                out.append(source[i])
            i += 1
    return "".join(out)


def collect_lean_files(root: Path) -> list[Path]:
    files = [root / "ComputeBrokerageSla.lean"]
    pkg_dir = root / "ComputeBrokerageSla"
    files.extend(sorted(pkg_dir.glob("*.lean")))
    return [f for f in files if f.exists()]


def extract_declarations(clean_src: str) -> tuple[str | None, list[tuple[str, str]]]:
    ns_match = re.search(r"^\s*namespace\s+([A-Za-z0-9_.]+)", clean_src, re.MULTILINE)
    namespace = ns_match.group(1) if ns_match else None
    decl_pattern = re.compile(
        r"^\s*(?:private\s+|protected\s+)?(theorem|lemma)\s+([A-Za-z0-9_']+)",
        re.MULTILINE,
    )
    decls: list[tuple[str, str]] = []
    for kind, name in decl_pattern.findall(clean_src):
        full_name = f"{namespace}.{name}" if namespace else name
        decls.append((kind, full_name))
    return namespace, decls


def parse_axiom_output(output: str) -> dict[str, set[str]]:
    results: dict[str, set[str]] = {}
    for m_none in re.finditer(
        r"^'([^']+)'\s+does not depend on any axioms\s*$", output, re.MULTILINE
    ):
        results[m_none.group(1)] = set()
    for m_dep in re.finditer(
        r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", output, re.DOTALL
    ):
        name = m_dep.group(1)
        raw_axs = m_dep.group(2).strip()
        axioms = {a.strip() for a in raw_axs.split(",") if a.strip()}
        results[name] = axioms
    return results


def main() -> int:
    root = Path(__file__).resolve().parent
    log_lines: list[str] = []

    def record(msg: str) -> None:
        print(msg)
        log_lines.append(msg)

    lean_files = collect_lean_files(root)
    if not lean_files:
        record("FAIL: No Lean files found.")
        return 1

    record(f"=== ComputeBrokerageSla Lean 4 Audit ({len(lean_files)} files) ===")

    # 1. Scan for forbidden tokens
    token_failures: list[str] = []
    all_theorems: list[tuple[str, str]] = []
    all_lemmas: list[tuple[str, str]] = []

    for lf in lean_files:
        rel = lf.relative_to(root)
        raw = lf.read_text(encoding="utf-8")
        clean = strip_lean_comments(raw)
        for pattern, label in FORBIDDEN_PATTERNS:
            if re.search(pattern, clean):
                token_failures.append(f"{rel}: forbidden token '{label}'")
        _, decls = extract_declarations(clean)
        thm_cnt = sum(1 for k, _ in decls if k == "theorem")
        lem_cnt = sum(1 for k, _ in decls if k == "lemma")
        record(f"  [SCAN] {rel}: {thm_cnt} theorems, {lem_cnt} lemmas, 0 forbidden tokens")
        for kind, full_name in decls:
            if kind == "theorem":
                all_theorems.append((str(rel), full_name))
            else:
                all_lemmas.append((str(rel), full_name))

    if token_failures:
        for fail in token_failures:
            record(f"FAIL: {fail}")
        return 1

    if not (50 <= len(all_theorems) <= 68):
        record(f"FAIL: Theorem count {len(all_theorems)} outside target range [50, 68].")
        return 1

    # 2. Run clean lake build and check for warnings
    record("\n=== Running `nice -n 15 lake build` ===")
    build_proc = subprocess.run(
        ["nice", "-n", "15", "lake", "build"],
        cwd=root,
        capture_output=True,
        text=True,
    )
    build_out = (build_proc.stdout + "\n" + build_proc.stderr).strip()
    if build_out:
        log_lines.append(build_out)
    if build_proc.returncode != 0:
        record("FAIL: `lake build` exited with non-zero status.")
        return 1
    if re.search(r"\bwarning:", build_out, re.IGNORECASE):
        record("FAIL: Compiler warning detected during `lake build`.")
        return 1
    record("  [PASS] `lake build` succeeded with 0 errors and 0 warnings.")

    # 3. Check #print axioms for every theorem and lemma
    all_decls = [("theorem", f, n) for f, n in all_theorems] + [
        ("lemma", f, n) for f, n in all_lemmas
    ]
    stdin_lines = ["import ComputeBrokerageSla"]
    for _, _, full_name in all_decls:
        stdin_lines.append(f"#print axioms {full_name}")
    stdin_payload = "\n".join(stdin_lines) + "\n"

    record(f"\n=== Auditing `#print axioms` across {len(all_decls)} declarations ===")
    axiom_proc = subprocess.run(
        ["nice", "-n", "15", "lake", "env", "lean", "--stdin"],
        cwd=root,
        input=stdin_payload,
        capture_output=True,
        text=True,
    )
    axiom_out = (axiom_proc.stdout + "\n" + axiom_proc.stderr).strip()
    log_lines.append("\n--- Raw #print axioms output ---")
    log_lines.append(axiom_out)

    if axiom_proc.returncode != 0:
        record("FAIL: `lake env lean --stdin` failed during axiom check.")
        (root / "lean_check.log").write_text("\n".join(log_lines) + "\n", encoding="utf-8")
        return 1

    parsed = parse_axiom_output(axiom_out)
    axiom_failures: list[str] = []
    for kind, rel_file, full_name in all_decls:
        if full_name not in parsed:
            axiom_failures.append(f"Missing axiom report for {kind} {full_name} ({rel_file})")
            continue
        used = parsed[full_name]
        disallowed = used - ALLOWED_AXIOMS
        if disallowed:
            axiom_failures.append(
                f"{kind} {full_name} ({rel_file}) uses disallowed axioms: {sorted(disallowed)}"
            )

    if axiom_failures:
        for fail in axiom_failures:
            record(f"FAIL: {fail}")
        (root / "lean_check.log").write_text("\n".join(log_lines) + "\n", encoding="utf-8")
        return 1

    record(f"  [PASS] Theorems verified: {len(all_theorems)} (target 50-68)")
    record(f"  [PASS] Supporting lemmas verified: {len(all_lemmas)}")
    record(
        f"  [PASS] 100% of {len(all_decls)} declarations depend only on "
        f"subsets of {sorted(ALLOWED_AXIOMS)}."
    )
    record("=== AUDIT PASSED 100% ===")

    (root / "lean_check.log").write_text("\n".join(log_lines) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
