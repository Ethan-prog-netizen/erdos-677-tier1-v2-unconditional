# Erdős Problem #677 — Lean 4 formalization of partial results (Tier 1 v2, narrowed)

> **FC-compiled (Lean 4.33.1, FC commit 4b7f4eea):** k=1, k=2, k=4 (incl. overlapping m ≥ n+2), adjacent blocks, large-shift and linear-shift C2 — see `formal_conjectures_port/`.

**Target (`FormalConjectures/ErdosProblems/677.lean`):** for all `k > 0`, `m ≥ n + k`: `lcm(m+1..m+k) ≠ lcm(n+1..n+k)`.

## What this package claims (and nothing more)

A **dependency-free (Init-only) Lean 4.14.0 formalization**, with Mathlib / formal-conjectures bridges, of the following **unconditional** statements. It is **not** a proof of `erdos_677`, **not** a proof of general `k = 3`, and it asserts **no new mathematics for k = 3 or k = 4**.

1. `k = 1` (`m ≥ n+1`), `k = 2` (`m ≥ n+2`), `k = 4` (`m ≥ n+2`, hence `m ≥ n+4`).
2. Adjacent blocks `m = n + k`, every `k ≥ 1`, every `n ≥ 0`.
3. Explicit side conditions on `(m, n, k)`: large shift `k(n+k) < m+k`; linear shift `m - n ≤ Ck` for `C = 2, 3, 4` and general `C` (with explicit lower bounds on `k`, `m`); `m ≥ 3n + 2k`; `m ≤ 2k`; `n = 0`; `3n + 8 ≤ k`.
4. Restricted-hypothesis eliminations: `M_k* ∣ (m-n)` (CRT-adversary), nearly-CRT corridors, the minimal-smooth-LCM subfamily (including its `k = 3` case), even shifts for `k = 3`, `20 ∣ (m-n)` for `k = 6`.
5. Auxiliary lemmas: Hanson `lcm(1..n) < 3^n`, Nair `lcm(1..n) ≥ 2^(n-1)`, ratio bound `m+k < 3(n+k)` for a collision, shift-window divisibility, and an algebraic Bilu–Tichy non-standard-pair statement for `k ≥ 3`.

## Removed from this version
The previous version contained two *conditional* theorems. **Both have been deleted:** the `k = 3` theorem that took the curve hypothesis `K3CurveHypothesis`, and `erdos677_fixed_k_finiteness_bridge` that took Bilu–Tichy (2000) as a hypothesis. The unconditional `k = 3` p-adic reduction / Weierstrass map / collision witness `L 3 3 = L 3 2 = 60` remain as lemmas; they do not close `k = 3`.

## Prior work and attribution
- **Lengths 3 and 4 were proved in print by Payam Danesh and Raoul Bianchetti** (*IJMTT* 72(9), September 2026), who also reduced `k = 5, 6` to genus-2 quotient curves (as recorded in the 1 Dec 2026 correction at erdosproblemaday.com/day/677-lcm-bridge). The `k = 4` result here is a formalization of known work.
- Adjacent blocks use Bertrand/Sylvester–Schur-type arguments (Erdős 1932/1934) formalized from scratch; the erdosproblemaday write-up records an adjacent-block argument via Sylvester–Schur and Nagura. No priority is claimed.
- Hanson (1972) and Nair (1982) are classical. Other public `k = 5/6` claims (MaxwellLaw/erdos-677-research, k4its1t/erdos-677-length-five, Julsgaard preprint) are **not** used or verified here.

## Layout and verification
- `core/` — Init-only Lean 4.14.0. `cd core && lake clean && lake build && lake env lean Erdos677Tier1V2/AxiomAudit.lean && python3 scripts/audit_tier1_v2.py` (40 audited theorems, axioms ⊆ `propext, Quot.sound, Classical.choice`).
- `mathlib_bridge/` — Mathlib v4.14.0 bridge (`lcmInterval` defined locally, identical body to FC's).
- `formal_conjectures_adapter/` — adapter using FC's `Finset.lcmInterval`, type-checked on v4.14.0 against a ℕ shim.
- `formal_conjectures_port/` — **compiled inside a live `google-deepmind/formal-conjectures` checkout** (Lean/Mathlib v4.33.1) for the subset: `k = 1, 2`, adjacent blocks, large shift, linear shift `C = 2`. See its README for the commit and reproduction steps. `k = 4` and the V2 modules are not ported to 4.33.1.
