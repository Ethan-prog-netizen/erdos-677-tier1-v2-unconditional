# Compiled inside a formal-conjectures checkout (Lean v4.33.1 / Mathlib v4.33.1)

Verified build: `google-deepmind/formal-conjectures` at commit `4b7f4eea89c40e7bcb940da6d0e40c176664767d` (toolchain `leanprover/lean4:v4.33.1`),
`lake exe cache get`, then `lake build Erdos677Tier1FCAdapter` => **Build completed successfully (816 jobs)**, 0 errors.
(Only "unused simp argument" linter warnings in the ported core.)

Contents
- `Erdos677Core/`, `Erdos677Core.lean`: the dependency-free core's `Erdos677` library (Basic, UniversalLcm, Bertrand, Ladders, SylvesterSchur, LinearShift) ported from Lean 4.14.0 to 4.33.1 and renamed `Erdos677Core` (the FC repo already has a `namespace Erdos677`). The only source edits besides renaming: two `dsimp only` -> `(try dsimp only)` in `Basic.lean`.
- `Erdos677Tier1FCAdapter.lean`: uses FC's own `Finset.lcmInterval` (imported from `FormalConjecturesForMathlib.Algebra.GCDMonoid.Finset`, no local redefinition). Theorems (axioms: propext, Classical.choice, Quot.sound only):
  `L_eq_fc_lcmInterval`, `erdos_677_k1_fc`, `erdos_677_k2_fc`, `erdos_677_adjacent_all_k_fc`, `erdos_677_of_large_shift_fc`, `erdos_677_linear_shift_C2_fc`.

To reproduce: copy these files into the FC checkout root and append to `lakefile.toml`:
```
[[lean_lib]]
name = "Erdos677Core"

[[lean_lib]]
name = "Erdos677Tier1FCAdapter"
```

NOT yet ported to 4.33.1 (still only in the Lean 4.14.0 core + Mathlib v4.14.0 bridge): k = 4 (`Erdos677K3K4`: Jacobi/Pell, many API renames), CRT-adversary, nearly-CRT, minimal-smooth, Bilu–Tichy, Hanson/Nair lower-beta modules.

## Update: k = 4 ported and compiled inside FC

`Erdos677K3K4/{Jacobi,K4Pell,K4}.lean` (ported to Lean v4.33.1 with lemma renames `Int.ofNat_*`→`Int.natCast_*`, `List.mem_cons_self`, `let`-variable shadowing) are added as lean_lib `Erdos677K3K4` in the FC checkout (commit `4b7f4eea89c40e7bcb940da6d0e40c176664767d`).
`lake build Erdos677Tier1FCAdapter` → Build completed successfully (819 jobs). Axioms of `erdos_677_k1_fc`, `k2_fc`, `k4_fc` (m ≥ n+4), `k4_strong_fc` (m ≥ n+2), `adjacent_all_k_fc`, `of_large_shift_fc`, `linear_shift_C2_fc`: only {propext, Classical.choice, Quot.sound}. All stated with FC's own `Finset.lcmInterval`.
(`lakefile.fc-snippet.toml.txt` is the FC lakefile used, for reference.)
