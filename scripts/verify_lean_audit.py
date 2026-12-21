#!/usr/bin/env python3
"""
Audit script for padic-self-affine-fourier:
1. Scans all Lean 4 source files for forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`).
2. Checks `paper/main.tex` brace/environment/label/ref/cite consistency.
3. Checks `README.md` and `paper/padic_self_affine_fourier.md` for zero bare half-width `~`.
4. Unless `--static-only` is passed, runs `lake build` inside `lean/` and verifies that
   all 19 exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"

EXPECTED_THEOREMS = [
    # FiniteRingHarmonic.lean (9 theorems)
    "PadicFourier.dft_mulPush",
    "PadicFourier.l1_mulPush_nonneg",
    "PadicFourier.l2_mulPush_fiber_bound",
    "PadicFourier.zmod_primePow_fiber_card",
    "PadicFourier.l2_mulPush_primePow_bound",
    "PadicFourier.dft_addConv",
    "PadicFourier.parseval_zmod",
    "PadicFourier.parseval_conv_mulPush",
    "PadicFourier.dft_eq_mathlib_dft",
    # BridgeAndPolarization.lean (6 theorems)
    "PadicFourier.fourth_moment_bridge_lower_upper",
    "PadicFourier.fourth_moment_bridge_const32",
    "PadicFourier.terminal_bound_one_line",
    "PadicFourier.multilinear_polarization_01_unnorm",
    "PadicFourier.multilinear_polarization_01",
    "PadicFourier.linear_set_lifting_induction",
    # CombinatorialCore.lean (4 theorems)
    "PadicFourier.ruzsa_triangle_dense_subset",
    "PadicFourier.smallDoubling_mul_closed",
    "PadicFourier.smallDoubling_add_sub_closed",
    "PadicFourier.fubini_ideal_energy_bound",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(src: str) -> str:
    # Remove block comments /- ... -/ and line comments -- ...
    out = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def audit_lean_sources() -> None:
    lean_files = sorted(
        list(LEAN_DIR.glob("*.lean")) + list((LEAN_DIR / "PadicFourier").glob("*.lean"))
    )
    if not lean_files:
        raise RuntimeError(f"No Lean source files found under {LEAN_DIR}")

    forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe)\b")
    for path in lean_files:
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments(raw)
        # Allow `#print axioms` commands in PadicFourier.lean
        cleaned_no_print = re.sub(r"#print\s+axioms\b", "", cleaned)
        matches = forbidden.findall(cleaned_no_print)
        if matches:
            raise RuntimeError(f"Forbidden Lean token(s) {matches} in {path}")
    print(f"[OK] Static Lean source scan passed ({len(lean_files)} files, 0 sorry/admit/axiom/native_decide).")


def audit_docs_and_tex() -> None:
    for rel in ["README.md", "paper/padic_self_affine_fourier.md"]:
        p = ROOT / rel
        text = p.read_text(encoding="utf-8")
        if "~" in text:
            raise RuntimeError(f"Bare tilde found in {rel}")
        print(f"[OK] Markdown tilde check passed: {rel} ({len(text.splitlines())} lines)")

    tex_path = ROOT / "paper/main.tex"
    tex = tex_path.read_text(encoding="utf-8")
    clean = re.sub(r"(?<!\\)%.*", "", tex)
    if clean.count("{") != clean.count("}"):
        raise RuntimeError("Unbalanced curly braces in paper/main.tex")
    labels = set(re.findall(r"\\label\{([^}]+)\}", clean))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", clean))
    bibs = set(re.findall(r"\\bibitem\{([^}]+)\}", clean))
    cites: set[str] = set()
    for grp in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", clean):
        for item in grp.split(","):
            cites.add(item.strip())
    if refs - labels:
        raise RuntimeError(f"Missing LaTeX labels for refs: {refs - labels}")
    if cites - bibs:
        raise RuntimeError(f"Missing bibliography entries for cites: {cites - bibs}")
    if bibs - cites:
        raise RuntimeError(f"Uncited bibliography entries: {bibs - cites}")
    print(
        f"[OK] LaTeX structural audit passed: paper/main.tex "
        f"({len(tex.splitlines())} lines, {len(labels)} labels, {len(cites)}/{len(bibs)} cites)."
    )


def audit_lake_build_and_axioms() -> None:
    proc = subprocess.run(
        ["lake", "build"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    output = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode != 0:
        print(output)
        raise RuntimeError(f"`lake build` failed with exit code {proc.returncode}")

    # Re-run `lake env lean PadicFourier.lean` to guarantee deterministic `#print axioms` stdout
    # even when `lake build` replayed cached oleans without printing info lines.
    check = subprocess.run(
        ["lake", "env", "lean", "PadicFourier.lean"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    check_out = (check.stdout or "") + "\n" + (check.stderr or "")
    if check.returncode != 0:
        print(check_out)
        raise RuntimeError(f"`lake env lean PadicFourier.lean` failed with exit code {check.returncode}")

    pattern = re.compile(r"'([^']+)'\s+depends on axioms:\s+\[([^\]]*)\]")
    found: dict[str, set[str]] = {}
    for thm, ax_str in pattern.findall(check_out):
        axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
        found[thm] = axioms

    for thm in EXPECTED_THEOREMS:
        if thm not in found:
            raise RuntimeError(f"Missing `#print axioms` output for expected theorem: {thm}")
        extra = found[thm] - ALLOWED_AXIOMS
        if extra:
            raise RuntimeError(f"Theorem {thm} uses disallowed axiom(s): {extra}")

    print(
        f"[OK] Lean 4.36.0 build & axiom audit passed: all {len(EXPECTED_THEOREMS)}/{len(EXPECTED_THEOREMS)} "
        f"exported theorems depend strictly on {sorted(ALLOWED_AXIOMS)}."
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--static-only",
        action="store_true",
        help="Skip `lake build` and only run static Lean/LaTeX/Markdown audits.",
    )
    args = parser.parse_args()

    audit_lean_sources()
    audit_docs_and_tex()
    if not args.static_only:
        audit_lake_build_and_axioms()
    return 0


if __name__ == "__main__":
    sys.exit(main())
