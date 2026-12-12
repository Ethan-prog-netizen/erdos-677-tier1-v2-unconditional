#!/usr/bin/env python3
"""
Kernel & Hygiene Audit Script for Erdős Problem #677 — Tier 1 v2 (`core/`).
Portable (zero hardcoded paths), read-only (does not overwrite repository files).
"""
import os
import re
import subprocess
import sys
from pathlib import Path

FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|opaque|unsafe|implemented_by|native_decide|ofReduceBool|trustCompiler)\b"
)
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def main() -> int:
    core_dir = Path(__file__).resolve().parent.parent
    lean_files = sorted(
        p for p in core_dir.rglob("*.lean")
        if ".lake" not in p.parts and p.name != "lakefile.lean"
    )
    print(f"[1/3] Scanning {len(lean_files)} Lean files for forbidden tokens...")
    violations = []
    for p in lean_files:
        cleaned = strip_lean_comments(p.read_text(encoding="utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), 1):
            if line.lstrip().startswith("#print axioms"):
                continue
            m = FORBIDDEN.search(line)
            if m:
                violations.append((p.relative_to(core_dir), lineno, m.group(0), line.strip()))
    if violations:
        for rel, ln, tok, txt in violations:
            print(f"  FORBIDDEN TOKEN {tok} in {rel}:{ln}: {txt}")
        return 1
    print(f"  PASS: 0 forbidden tokens across {len(lean_files)} Lean files.")

    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

    print("[2/3] Running `lake build`...")
    res = subprocess.run(["lake", "build"], cwd=core_dir, env=env, capture_output=True, text=True)
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr)
        return res.returncode
    combined = res.stdout + "\n" + res.stderr
    if re.search(r"\bwarning\b", combined, re.IGNORECASE):
        print("  WARNING detected in build output:")
        print(combined)
        return 1
    print("  PASS: `lake build` succeeded with 0 errors and 0 warnings.")

    print("[3/3] Running `lake env lean Erdos677Tier1V2/AxiomAudit.lean`...")
    aud = subprocess.run(
        ["lake", "env", "lean", "Erdos677Tier1V2/AxiomAudit.lean"],
        cwd=core_dir,
        env=env,
        capture_output=True,
        text=True,
    )
    if aud.returncode != 0:
        print(aud.stdout)
        print(aud.stderr)
        return aud.returncode

    lines = [ln.strip() for ln in aud.stdout.splitlines() if ln.strip()]
    if len(lines) != 40:
        print(f"  ERROR: Expected 40 axiom audit lines, got {len(lines)}.")
        return 1
    for ln in lines:
        m = re.search(r"depends on axioms: \[(.*?)\]", ln)
        if m:
            axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
            bad = axs - ALLOWED_AXIOMS
            if bad:
                print(f"  DISALLOWED AXIOMS {bad} in: {ln}")
                return 1
        elif "does not depend on any axioms" not in ln:
            print(f"  UNEXPECTED LINE: {ln}")
            return 1

    print(f"  PASS: All {len(lines)} audited theorems use only standard Lean core axioms.")
    print("ALL TIER 1 V2 KERNEL AUDITS PASSED 100%")
    return 0


if __name__ == "__main__":
    sys.exit(main())
