import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Order.Interval.Finset.Nat
import Erdos677Tier1V2

/-!
# Mathlib & Formal Conjectures Bridge — Erdős Problem #677 Tier 1 v2

Bridges `Erdos677.L k n` from `../core` to the exact `Finset.lcmInterval` definition in
`google-deepmind/formal-conjectures`:
- `FormalConjecturesForMathlib/Algebra/GCDMonoid/Finset.lean`:
  `def Finset.lcmInterval (n k : α) : α := (Finset.Ioc n (n + k)).lcm id`
- `FormalConjectures/ErdosProblems/677.lean`:
  `∀ (m n k : ℕ), k > 0 → m ≥ n + k → lcmInterval m k ≠ lcmInterval n k`

Scope: Verified partial results toward Erdős Problem #677 (NOT a proof of the full open
conjecture). Every theorem in this bridge file is 100% unconditional (zero `sorry`, zero
custom `axiom`, zero hypothesis bundles). General `k = 3` (which depends on
`Erdos677K3K4.K3CurveHypothesis`) and `erdos677_fixed_k_finiteness_bridge` (which takes
Bilu-Tichy 2000, Theorem 1.1 as an explicit hypothesis) live in `../core` and are
explicitly marked conditional in `README.md`.
-/

namespace Erdos677Tier1V2MathlibBridge

/-- Exact `ℕ` specialization of `Finset.lcmInterval` from
    `FormalConjecturesForMathlib/Algebra/GCDMonoid/Finset.lean`. -/
def lcmInterval (n k : ℕ) : ℕ :=
  (Finset.Ioc n (n + k)).lcm id

/-- Definitional equivalence `Erdos677.L k n = (Finset.Ioc n (n + k)).lcm id`. -/
theorem L_eq_finset_lcm (n k : ℕ) :
    Erdos677.L k n = (Finset.Ioc n (n + k)).lcm id := by
  apply Nat.dvd_antisymm
  · exact Erdos677.L_dvd_of_forall_Ioc fun x hlo hhi =>
      Finset.dvd_lcm (Finset.mem_Ioc.mpr ⟨hlo, hhi⟩)
  · exact Finset.lcm_dvd fun x hx => by
      rcases Finset.mem_Ioc.mp hx with ⟨hlo, hhi⟩
      exact Erdos677.dvd_L_of_Ioc hlo hhi

theorem L_eq_lcmInterval (n k : ℕ) : Erdos677.L k n = lcmInterval n k :=
  L_eq_finset_lcm n k

/-! ## 1. Small-`k` Unconditional Closures (`k = 1, 2, 4`) -/

theorem erdos_677_k1_fc (m n : ℕ) (hmn : m ≥ n + 1) :
    lcmInterval m 1 ≠ lcmInterval n 1 := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1.erdos_677_k1 hmn

theorem erdos_677_k2_fc (m n : ℕ) (hmn : m ≥ n + 2) :
    lcmInterval m 2 ≠ lcmInterval n 2 := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1.erdos_677_k2 (by omega)

theorem erdos_677_k4_strong_fc (m n : ℕ) (hmn : m ≥ n + 2) :
    lcmInterval m 4 ≠ lcmInterval n 4 := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1.erdos_677_k4_strong m n hmn

theorem erdos_677_k4_fc (m n : ℕ) (hmn : m ≥ n + 4) :
    lcmInterval m 4 ≠ lcmInterval n 4 := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1.erdos_677_k4 m n hmn

/-! ## 2. Adjacent-Block, Hanson/Nair Bounds, Ratio 3 & Linear-Shift Closures -/

theorem erdos_677_adjacent_all_k_fc (n k : ℕ) (hk : k > 0) :
    lcmInterval (n + k) k ≠ lcmInterval n k := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1.erdos_677_adjacent_all_k hk

theorem hanson_lcmInterval_lt_three_pow_fc (n : ℕ) (hn : n > 0) :
    lcmInterval 0 n < 3 ^ n := by
  rw [← L_eq_lcmInterval]
  exact Erdos677Tier1.hanson_lcm0_lt_three_pow n hn

theorem nair_lcmInterval_ge_two_pow_fc (n : ℕ) (hn : 1 ≤ n) :
    2 ^ (n - 1) ≤ lcmInterval 0 n := by
  rw [← L_eq_lcmInterval]
  exact Erdos677Tier1V2.nair_L0_ge_two_pow hn

theorem erdos_677_ratio_bound_three_fc (m n k : ℕ) (hk : k > 0) (hnm : n ≤ m)
    (heq : lcmInterval m k = lcmInterval n k) :
    m + k < 3 * (n + k) := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval] at heq
  exact Erdos677Tier1.erdos_677_ratio_bound_three hk hnm heq

theorem erdos_677_of_m_ge_three_n_plus_two_k_fc (m n k : ℕ) (hk : k > 0)
    (hge : m ≥ 3 * n + 2 * k) :
    lcmInterval m k ≠ lcmInterval n k := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1.erdos_677_of_m_ge_three_n_plus_two_k hk hge

theorem erdos_677_of_m_le_two_k_fc (m n k : ℕ) (hk : k > 0) (hmn : m ≥ n + k) (hm : m ≤ 2 * k) :
    lcmInterval m k ≠ lcmInterval n k := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1.erdos_677_of_m_le_two_k hk hmn hm

theorem erdos_677_of_n_eq_zero_fc (m k : ℕ) (hk : k > 0) (hm : m ≥ k) :
    lcmInterval m k ≠ lcmInterval 0 k := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1.erdos_677_of_n_eq_zero hk hm

theorem erdos_677_of_large_shift_fc (m n k : ℕ) (hk : k > 0) (hlarge : k * (n + k) < m + k) :
    lcmInterval m k ≠ lcmInterval n k := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1.erdos_677_of_large_shift hk hlarge

theorem erdos_677_linear_shift_C2_fc (m n k : ℕ) (hk : 432 ≤ k) (hmn : m ≥ n + k)
    (hD : m - n ≤ 2 * k) (hm_lo : k ^ 8 < m + k) :
    lcmInterval m k ≠ lcmInterval n k := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1.erdos_677_linear_shift_C2 hk hmn hD hm_lo

theorem erdos_677_linear_shift_C3_fc (m n k : ℕ) (hk : 1720 ≤ k) (hmn : m ≥ n + k)
    (hD : m - n ≤ 3 * k) (hm_lo : k ^ 10 < m + k) :
    lcmInterval m k ≠ lcmInterval n k := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1.erdos_677_linear_shift_C3 hk hmn hD hm_lo

theorem erdos_677_linear_shift_C4_fc (m n k : ℕ) (hk : 16416 ≤ k) (hmn : m ≥ n + k)
    (hD : m - n ≤ 4 * k) (hm_lo : k ^ 12 < m + k) :
    lcmInterval m k ≠ lcmInterval n k := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1.erdos_677_linear_shift_C4 hk hmn hD hm_lo

theorem erdos_677_linear_shift_explicit_fc (C m n k : ℕ) (hC : 1 ≤ C) (hk : k > 0)
    (hmn : m ≥ n + k) (hD : m - n ≤ C * k) (hk_lo : 4 * 4 ^ (2 * (C + 1)) ≤ k)
    (hm_lo : k ^ 4 < m + k) :
    lcmInterval m k ≠ lcmInterval n k := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1.erdos_677_linear_shift_explicit hC hk hmn hD hk_lo hm_lo

/-! ## 3. CRT-Adversary & Nearly-CRT Shift Eliminations (All `k ≥ 1`) -/

theorem erdos_677_of_sharpModulus_dvd_diff_fc (m n k : ℕ) (hk : k ≥ 1) (hnm : n < m)
    (hD : Erdos677CRTAdversary.sharpModulus k ∣ (m - n)) :
    lcmInterval m k ≠ lcmInterval n k := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1V2.erdos_677_of_sharpModulus_dvd_diff hk hnm hD

theorem erdos_677_of_L0_pred_dvd_diff_fc (m n k : ℕ) (hk : k ≥ 1) (hnm : n < m)
    (hD : lcmInterval 0 (k - 1) ∣ (m - n)) :
    lcmInterval m k ≠ lcmInterval n k := by
  rw [← L_eq_lcmInterval] at hD
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1V2.erdos_677_of_L0_pred_dvd_diff hk hnm hD

theorem erdos_677_of_L0_dvd_diff_fc (m n k : ℕ) (hk : k ≥ 1) (hnm : n < m)
    (hD : lcmInterval 0 k ∣ (m - n)) :
    lcmInterval m k ≠ lcmInterval n k := by
  rw [← L_eq_lcmInterval] at hD
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1V2.erdos_677_of_L0_dvd_diff hk hnm hD

theorem erdos_677_k3_even_diff_fc (m n : ℕ) (hnm : n < m) (h2 : 2 ∣ (m - n)) :
    lcmInterval m 3 ≠ lcmInterval n 3 := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1V2.erdos_677_k3_even_diff hnm h2

theorem erdos_677_k6_twenty_dvd_diff_fc (m n : ℕ) (hnm : n < m) (h20 : 20 ∣ (m - n)) :
    lcmInterval m 6 ≠ lcmInterval n 6 := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1V2.erdos_677_k6_twenty_dvd_diff hnm h20

theorem erdos_677_nearly_crt_poly_corridor_fc (m n k Q A B : ℕ) (hk : 2 ≤ k) (hnm : n < m)
    (hQ : 1 ≤ Q) (hQA : Q ≤ k ^ A) (hnB : n + k ≤ k ^ B)
    (hdiv : Erdos677NearlyCRT.MStar k ∣ Q * (m - n))
    (hthresh : k ^ (2 * A + B) < 2 ^ (k - 2)) :
    lcmInterval m k ≠ lcmInterval n k := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1V2.erdos_677_nearly_crt_poly_corridor hk hnm hQ hQA hnB hdiv hthresh

theorem erdos_677_single_prime_corridor_cubic_fc (m n k p : ℕ) (hk : 26 ≤ k) (hnm : n < m)
    (hp : Erdos677NearlyCRT.IsPrime p) (hpk : p ≤ k) (hcorr : n + k ≤ k ^ 3)
    (hdiv : Erdos677NearlyCRT.MStar k ∣ p * (m - n)) :
    lcmInterval m k ≠ lcmInterval n k := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1V2.erdos_677_single_prime_corridor_cubic hk hnm hp hpk hcorr hdiv

/-! ## 4. Shift-Window Divisibility, Minimal-Smooth-LCM & Bilu-Tichy Obstruction -/

theorem lcmInterval_dvd_shift_window_fc (m n k : ℕ) (hk : 1 ≤ k) (hmn : n + k ≤ m)
    (heq : lcmInterval m k = lcmInterval n k) :
    lcmInterval m k ∣ lcmInterval (m - n - k) (2 * k - 1) := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval] at heq
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1V2.lcm_dvd_shift_window hk hmn heq

theorem minimal_smooth_ratio_bound_fc (m n k : ℕ) (hk : k ≥ 1) (hmn : n ≤ m)
    (heq : lcmInterval m k = lcmInterval n k)
    (hms : Erdos677MinimalSmoothLCM.MinimalSmoothLCM m k) :
    (m + k) ^ k * k ≤ (n + k) ^ k * lcmInterval 0 k := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval] at heq
  rw [← L_eq_lcmInterval]
  exact Erdos677Tier1V2.minimal_smooth_ratio_bound hk hmn heq hms

theorem minimal_smooth_shift_floor_fc (m n k : ℕ) (hk : k ≥ 2) (hmn : m ≥ n + k)
    (heq : lcmInterval m k = lcmInterval n k)
    (hms : Erdos677MinimalSmoothLCM.MinimalSmoothLCM m k) :
    (m + 1) ^ k < (m - n) ^ (2 * k - 1) := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval] at heq
  exact Erdos677Tier1V2.minimal_smooth_shift_floor hk hmn heq hms

theorem erdos_677_k3_minimal_smooth_fc (m n : ℕ) (hmn : m ≥ n + 3)
    (hms_m : Erdos677MinimalSmoothLCM.MinimalSmoothLCM m 3)
    (hms_n : Erdos677MinimalSmoothLCM.MinimalSmoothLCM n 3) :
    lcmInterval m 3 ≠ lcmInterval n 3 := by
  rw [← L_eq_lcmInterval, ← L_eq_lcmInterval]
  exact Erdos677Tier1V2.erdos_677_k3_minimal_smooth hmn hms_m hms_n

theorem not_bilu_tichy_standard_pair_all_k_ge_3_fc (k A B : ℕ) (hk : 3 ≤ k) (hAB : B < A) :
    ¬ Erdos677BiluTichy.IsBiluTichyComposition k A B :=
  Erdos677Tier1V2.not_bilu_tichy_standard_pair_all_k_ge_3 hk hAB

end Erdos677Tier1V2MathlibBridge
