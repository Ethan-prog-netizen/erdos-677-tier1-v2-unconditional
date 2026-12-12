import Erdos677
import Erdos677K3K4.Jacobi
import Erdos677K3K4.K4Pell
import Erdos677K3K4.K4
import Erdos677K3K4.K3
import Erdos677LowerBeta

/-!
# Erdős Problem #677 — Unified Tier 1 Unconditional Lean 4.14.0 Formalization

Target reference: `https://lefttosolve.com/p/Erdos677.erdos_677`
(`FormalConjectures/ErdosProblems/677.lean`).

Scope: **100% unconditional, zero-hypothesis-bundle partial results** toward Erdős Problem #677
(zero `sorry`, zero custom `axiom`, zero `native_decide`, pure Lean 4.14.0 `Init`-only).
This package does NOT claim a proof of the full open conjecture.

All headline theorems below are unified onto the single canonical block-LCM function
`Erdos677.L k n := lcm(n + 1, ..., n + k)`:
1. **`k = 1`, `k = 2`, and `k = 4` (100% Unconditional):**
   - `erdos_677_k1`, `erdos_677_k2`, `erdos_677_k4`, `erdos_677_k4_strong`
2. **All Adjacent Blocks (`m = n + k`, ∀ `k ≥ 1`, `n ∈ ℕ`):**
   - `erdos_677_adjacent_all_k` (via from-scratch `bertrand_postulate` & `sylvester_schur`)
3. **Hanson's Theorem & Lower-β Unconditional Exclusions:**
   - `hanson_lcm0_lt_three_pow` (`lcm(1, ..., n) < 3^n`)
   - `erdos_677_ratio_bound_three` (`L k m = L k n → m + k < 3 * (n + k)`)
   - `erdos_677_of_m_ge_three_n_plus_two_k` (`m ≥ 3*n + 2*k → L k m ≠ L k n`)
   - `erdos_677_of_m_le_two_k` (`m ≤ 2*k → L k m ≠ L k n`)
   - `erdos_677_of_n_eq_zero` (`n = 0, m ≥ k → L k m ≠ L k 0`)
   - `erdos_677_of_three_n_plus_eight_le_k`
4. **Large Shifts & Linear Shifts (`D = m - n ≤ C * k`):**
   - `erdos_677_of_large_shift`, `erdos_677_linear_shift_C2`, `C3`, `C4`, `general`, `explicit`
5. **Exact `k = 3` Unconditional Reduction & Weierstrass Map:**
   - `k3_reduction`, `k3_weierstrass_map`, `k3_overlap_collision`
-/

namespace Erdos677Tier1

/-! ## 1. Exact Definitional Bridges Between All Three Block-LCM Definitions -/

/-- Exact equality `Erdos677.L 3 m = Erdos677K3K4.L3 m`. -/
theorem L_three_eq_L3 (m : Nat) : Erdos677.L 3 m = Erdos677K3K4.L3 m := by
  have h1 : Erdos677.L 1 m = m + 1 := Erdos677.L_one m
  change Nat.lcm (Nat.lcm (Erdos677.L 1 m) (m + 1 + 1)) (m + 2 + 1) =
         Nat.lcm (Nat.lcm (m + 1) (m + 2)) (m + 3)
  rw [h1]

/-- Exact equality `Erdos677.L 4 m = Erdos677K3K4.L4 m`. -/
theorem L_four_eq_L4 (m : Nat) : Erdos677.L 4 m = Erdos677K3K4.L4 m := by
  change Nat.lcm (Erdos677.L 3 m) (m + 3 + 1) = Nat.lcm (Erdos677K3K4.L3 m) (m + 4)
  rw [L_three_eq_L3]

/-- Exact equality `Erdos677.L k m = Erdos677LowerBeta.lcmBlock m k` for all `k, m`. -/
theorem L_eq_lcmBlock (k m : Nat) : Erdos677.L k m = Erdos677LowerBeta.lcmBlock m k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Erdos677.L, Erdos677LowerBeta.lcmBlock, ih]

/-! ## 2. Unified Unconditional Small-`k` Closures (`k = 1, 2, 4`) -/

theorem erdos_677_k1 {m n : Nat} (hmn : n + 1 ≤ m) :
    Erdos677.L 1 m ≠ Erdos677.L 1 n :=
  Erdos677.erdos_677_k1 hmn

theorem erdos_677_k2 {m n : Nat} (hmn : n + 1 ≤ m) :
    Erdos677.L 2 m ≠ Erdos677.L 2 n :=
  Erdos677.erdos_677_k2 hmn

/-- **100% Unconditional Strong Closure for `k = 4` (`m ≥ n + 2`)** on canonical `Erdos677.L 4`. -/
theorem erdos_677_k4_strong (m n : Nat) (hmn : m ≥ n + 2) :
    Erdos677.L 4 m ≠ Erdos677.L 4 n := by
  rw [L_four_eq_L4, L_four_eq_L4]
  exact Erdos677K3K4.erdos_677_k4_strong m n hmn

/-- **100% Unconditional Closure for `k = 4` (`m ≥ n + 4`)** on canonical `Erdos677.L 4`. -/
theorem erdos_677_k4 (m n : Nat) (hmn : m ≥ n + 4) :
    Erdos677.L 4 m ≠ Erdos677.L 4 n :=
  erdos_677_k4_strong m n (by omega)

/-- Unique overlapping collision at `k = 3`: `L 3 3 = L 3 2 = 60`. -/
theorem k3_overlap_collision : Erdos677.L 3 3 = Erdos677.L 3 2 ∧ Erdos677.L 3 2 = 60 := by
  rw [L_three_eq_L3, L_three_eq_L3]
  rcases Erdos677K3K4.k3_overlap_collision with ⟨h1, h2, _⟩
  exact ⟨h1.trans h2.symm, h2⟩

/-! ## 3. Unified Unconditional Adjacent-Block & Linear-Shift Closures -/

theorem erdos_677_adjacent_all_k {k n : Nat} (hk : 1 ≤ k) :
    Erdos677.L k (n + k) ≠ Erdos677.L k n :=
  Erdos677.erdos_677_adjacent_all_k hk

theorem erdos_677_of_large_shift {k m n : Nat} (hk : 1 ≤ k) (hlarge : k * (n + k) < m + k) :
    Erdos677.L k m ≠ Erdos677.L k n :=
  Erdos677.erdos_677_of_large_shift hk hlarge

theorem erdos_677_linear_shift_C2 {k m n : Nat} (hk : 432 ≤ k) (hmn : n + k ≤ m)
    (hD : m - n ≤ 2 * k) (hm_lo : k ^ 8 < m + k) :
    Erdos677.L k m ≠ Erdos677.L k n :=
  Erdos677.erdos_677_linear_shift_C2 hk hmn hD hm_lo

theorem erdos_677_linear_shift_C3 {k m n : Nat} (hk : 1720 ≤ k) (hmn : n + k ≤ m)
    (hD : m - n ≤ 3 * k) (hm_lo : k ^ 10 < m + k) :
    Erdos677.L k m ≠ Erdos677.L k n :=
  Erdos677.erdos_677_linear_shift_C3 hk hmn hD hm_lo

theorem erdos_677_linear_shift_C4 {k m n : Nat} (hk : 16416 ≤ k) (hmn : n + k ≤ m)
    (hD : m - n ≤ 4 * k) (hm_lo : k ^ 12 < m + k) :
    Erdos677.L k m ≠ Erdos677.L k n :=
  Erdos677.erdos_677_linear_shift_C4 hk hmn hD hm_lo

theorem erdos_677_linear_shift_general {C k m n : Nat} (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hmn : n + k ≤ m) (hD : m - n ≤ C * k)
    (hk_lo : 4 * Erdos677.pi (4 ^ (2 * (C + 1))) ≤ k) (hm_lo : k ^ 4 < m + k) :
    Erdos677.L k m ≠ Erdos677.L k n :=
  Erdos677.erdos_677_linear_shift_general hC hk hmn hD hk_lo hm_lo

theorem erdos_677_linear_shift_explicit {C k m n : Nat} (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hmn : n + k ≤ m) (hD : m - n ≤ C * k)
    (hk_lo : 4 * 4 ^ (2 * (C + 1)) ≤ k) (hm_lo : k ^ 4 < m + k) :
    Erdos677.L k m ≠ Erdos677.L k n :=
  Erdos677.erdos_677_linear_shift_explicit hC hk hmn hD hk_lo hm_lo

/-! ## 4. Unified Unconditional Hanson & Lower-`β` Closures -/

/-- Hanson's Theorem: `lcm(1, ..., n) < 3^n` for all `n ≥ 1`. -/
theorem hanson_lcm0_lt_three_pow (n : Nat) (hn : 1 ≤ n) :
    Erdos677.L n 0 < 3 ^ n := by
  rw [L_eq_lcmBlock]
  exact Erdos677LowerBeta.lcm0_lt_three_pow n hn

/-- Exact Ratio Bound: `L k m = L k n → m + k < 3 * (n + k)` for all `k ≥ 1`, `n ≤ m`. -/
theorem erdos_677_ratio_bound_three {k m n : Nat} (hk : 1 ≤ k) (hnm : n ≤ m)
    (heq : Erdos677.L k m = Erdos677.L k n) :
    m + k < 3 * (n + k) := by
  rw [L_eq_lcmBlock, L_eq_lcmBlock] at heq
  exact Erdos677LowerBeta.erdos677_ratio_bound_three hk hnm heq

/-- Unconditional exclusion of `m ≥ 3 * n + 2 * k`. -/
theorem erdos_677_of_m_ge_three_n_plus_two_k {k m n : Nat} (hk : 1 ≤ k)
    (hm : 3 * n + 2 * k ≤ m) :
    Erdos677.L k m ≠ Erdos677.L k n := by
  rw [L_eq_lcmBlock, L_eq_lcmBlock]
  exact Erdos677LowerBeta.erdos677_of_m_ge_three_n_plus_two_k hk hm

/-- Unconditional exclusion of `m ≤ 2 * k` (`m ≥ n + k`). -/
theorem erdos_677_of_m_le_two_k {k m n : Nat} (hk : 1 ≤ k) (hsep : n + k ≤ m)
    (hm : m ≤ 2 * k) :
    Erdos677.L k m ≠ Erdos677.L k n := by
  rw [L_eq_lcmBlock, L_eq_lcmBlock]
  exact Erdos677LowerBeta.erdos677_of_m_le_two_k hk hsep hm

/-- Unconditional exclusion of `n = 0` (`m ≥ k`, `k ≥ 1`). -/
theorem erdos_677_of_n_eq_zero {k m : Nat} (hk : 1 ≤ k) (hm : k ≤ m) :
    Erdos677.L k m ≠ Erdos677.L k 0 := by
  rw [L_eq_lcmBlock, L_eq_lcmBlock]
  exact Erdos677LowerBeta.erdos677_of_n_eq_zero hk hm

/-- Unconditional exclusion of `3 * n + 8 ≤ k` (`m ≥ n + k`). -/
theorem erdos_677_of_three_n_plus_eight_le_k {k m n : Nat} (hk : 1 ≤ k)
    (hsep : n + k ≤ m) (h3n : 3 * n + 8 ≤ k) :
    Erdos677.L k m ≠ Erdos677.L k n := by
  rw [L_eq_lcmBlock, L_eq_lcmBlock]
  exact Erdos677LowerBeta.erdos677_of_three_n_plus_eight_le_k hk hsep h3n

/-! ## 5. Re-export Foundational Number Theory Theorems -/

export Erdos677 (
  L
  dvd_L_of_Ioc
  L_dvd_of_forall_Ioc
  L_dvd_iff
  bertrand_postulate
  sylvester_schur
  chebyshev_pi_bound
  prime_cap
)

export Erdos677K3K4 (
  jacobi_reciprocity
  k3_reduction
  k3_weierstrass_map
)

export Erdos677LowerBeta (
  exists_prime_in_three_four
)

end Erdos677Tier1
