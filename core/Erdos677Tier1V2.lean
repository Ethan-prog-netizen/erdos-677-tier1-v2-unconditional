import Erdos677Tier1
import Erdos677Tier1V2.CRTAdversary
import Erdos677Tier1V2.NearlyCRTAndPrimePower
import Erdos677Tier1V2.ValuationSpectrum
import Erdos677Tier1V2.SmallRelativeGap
import Erdos677Tier1V2.MinimalSmoothLCM
import Erdos677Tier1V2.BiluTichyFiniteness

/-!
# Erdős Problem #677 — Unified Tier 1 v2 Unconditional Core

Unifies Tier 1 v1 (`Erdos677Tier1`: `k = 1, 2, 4`, adjacent blocks, Hanson bound,
ratio bound 3, lower-range exclusions, large and linear shifts) with six additional
pure `Init`-only unconditional formalizations onto the single canonical definition
`Erdos677.L k n := lcm(n+1, ..., n+k)`:

1. `CRTAdversary` (Prompt 190): Book-proof all-`k` CRT-adversary elimination (`M_k* ∣ D`).
2. `NearlyCRTAndPrimePower` (Prompt 224): Nair's bound `2^(n-1) ≤ L0(n)`, universal
   valuation spectrum, nearly-CRT polynomial corridor kills, and prime-power shifts.
3. `ValuationSpectrum` (Prompt 191): Sharpened per-prime valuation bound, ratio-GCD master
   law, and `m ≤ gcd(D, L0(k-1))` elimination.
4. `SmallRelativeGap` (Prompt 192): Exact shift-window divisibility sandwich and power bound.
5. `MinimalSmoothLCM` (Prompt 213): Minimal-smooth-LCM residue exclusion, ratio ceiling,
   zero-loss shift floor `(m+1)^k < D^(2k-1)`, and exact `k = 3` closure on this subfamily.
6. `BiluTichyFiniteness` (Prompt 211): Unconditional elimination of all 5 Bilu-Tichy
   standard pair families for `(B * P_k(x), A * P_k(y))` for all `k ≥ 3`, plus a clean
   hypothesis-explicit fixed-`k` finiteness bridge.

Honesty note: This is a verified collection of partial results toward Erdős Problem #677,
NOT a proof of the full open conjecture. In particular, general `k = 3` remains conditional
on `Erdos677K3K4.K3CurveHypothesis` (while the minimal-smooth-LCM subfamily of `k = 3` is
closed unconditionally below), and `erdos677_fixed_k_finiteness_bridge` takes Bilu-Tichy
(2000, Theorem 1.1) and the bounded-ratio reduction as explicit hypotheses.
-/

namespace Erdos677Tier1V2

/-! ## Canonical `Erdos677.L` Equivalence Bridges -/

theorem crtLcmBlock_eq_L (m k : Nat) :
    Erdos677CRTAdversary.lcmBlock m k = Erdos677.L k m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Erdos677CRTAdversary.lcmBlock, Erdos677.L, ih]

theorem nearlyCrtLcmBlock_eq_L (m k : Nat) :
    Erdos677NearlyCRT.lcmBlock m k = Erdos677.L k m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Erdos677NearlyCRT.lcmBlock, Erdos677.L, ih]

theorem valSpecBlockLcm_eq_L (m k : Nat) :
    Erdos677ValuationSpectrumD.blockLcm m k = Erdos677.L k m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Erdos677ValuationSpectrumD.blockLcm, Erdos677.L, ih]

theorem smallGapLcmRange_eq_L (m k : Nat) :
    Erdos677SmallRelativeGap.lcmRange m k = Erdos677.L k m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Erdos677SmallRelativeGap.lcmRange, Erdos677.L, ih]

theorem minimalSmoothLk_eq_L (m k : Nat) :
    Erdos677MinimalSmoothLCM.Lk m k = Erdos677.L k m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Erdos677MinimalSmoothLCM.Lk, Erdos677.L, ih, Nat.add_assoc]

/-! ## 1. CRT-Adversary Elimination (All `k ≥ 1`, All `n < m`) -/

theorem erdos_677_of_sharpModulus_dvd_diff {m n k : Nat} (hk : k ≥ 1) (hnm : n < m)
    (hD : Erdos677CRTAdversary.sharpModulus k ∣ (m - n)) :
    Erdos677.L k m ≠ Erdos677.L k n := by
  rw [← crtLcmBlock_eq_L, ← crtLcmBlock_eq_L]
  exact Erdos677CRTAdversary.lcmBlock_ne_of_sharpModulus_dvd_diff hk hnm hD

theorem erdos_677_of_L0_pred_dvd_diff {m n k : Nat} (hk : k ≥ 1) (hnm : n < m)
    (hD : Erdos677.L (k - 1) 0 ∣ (m - n)) :
    Erdos677.L k m ≠ Erdos677.L k n := by
  rw [← crtLcmBlock_eq_L] at hD
  rw [← crtLcmBlock_eq_L, ← crtLcmBlock_eq_L]
  exact Erdos677CRTAdversary.lcmBlock_ne_of_lcmBlock_pred_dvd_diff hk hnm hD

theorem erdos_677_of_L0_dvd_diff {m n k : Nat} (hk : k ≥ 1) (hnm : n < m)
    (hD : Erdos677.L k 0 ∣ (m - n)) :
    Erdos677.L k m ≠ Erdos677.L k n := by
  rw [← crtLcmBlock_eq_L] at hD
  rw [← crtLcmBlock_eq_L, ← crtLcmBlock_eq_L]
  exact Erdos677CRTAdversary.lcmBlock_ne_of_lcmBlock_zero_dvd_diff hk hnm hD

theorem erdos_677_k3_even_diff {m n : Nat} (hnm : n < m) (h2 : 2 ∣ (m - n)) :
    Erdos677.L 3 m ≠ Erdos677.L 3 n := by
  rw [← crtLcmBlock_eq_L, ← crtLcmBlock_eq_L]
  exact Erdos677CRTAdversary.erdos_677_k3_even_diff hnm h2

theorem erdos_677_k6_twenty_dvd_diff {m n : Nat} (hnm : n < m) (h20 : 20 ∣ (m - n)) :
    Erdos677.L 6 m ≠ Erdos677.L 6 n := by
  rw [← crtLcmBlock_eq_L, ← crtLcmBlock_eq_L]
  exact Erdos677CRTAdversary.erdos_677_k6_twenty_dvd_diff hnm h20

/-! ## 2. Nair Lower Bound, Nearly-CRT Corridor Kills & Prime-Power Shifts -/

theorem nair_L0_ge_two_pow {n : Nat} (hn : 1 ≤ n) :
    2 ^ (n - 1) ≤ Erdos677.L n 0 := by
  rw [← nearlyCrtLcmBlock_eq_L]
  exact Erdos677NearlyCRT.L0_ge_two_pow hn

theorem erdos_677_nearly_crt_poly_corridor {m n k Q A B : Nat} (hk : 2 ≤ k) (hnm : n < m)
    (hQ : 1 ≤ Q) (hQA : Q ≤ k ^ A) (hnB : n + k ≤ k ^ B)
    (hdiv : Erdos677NearlyCRT.MStar k ∣ Q * (m - n))
    (hthresh : k ^ (2 * A + B) < 2 ^ (k - 2)) :
    Erdos677.L k m ≠ Erdos677.L k n := by
  rw [← nearlyCrtLcmBlock_eq_L, ← nearlyCrtLcmBlock_eq_L]
  exact Erdos677NearlyCRT.nearly_crt_poly_corridor_kill hk hnm hQ hQA hnB hdiv hthresh

theorem erdos_677_single_prime_corridor_cubic {m n k p : Nat} (hk : 26 ≤ k) (hnm : n < m)
    (hp : Erdos677NearlyCRT.IsPrime p) (hpk : p ≤ k) (hcorr : n + k ≤ k ^ 3)
    (hdiv : Erdos677NearlyCRT.MStar k ∣ p * (m - n)) :
    Erdos677.L k m ≠ Erdos677.L k n := by
  rw [← nearlyCrtLcmBlock_eq_L, ← nearlyCrtLcmBlock_eq_L]
  exact Erdos677NearlyCRT.single_prime_corridor_kill_cubic hk hnm hp hpk hcorr hdiv

theorem prime_power_shift_no_fixed_point {m n q a i : Nat}
    (hq : Erdos677NearlyCRT.IsPrime q) (hshift : m = n + q ^ a) :
    Nat.gcd (m + i) (n + i) ∣ q ^ a ∧
    ∀ r, Erdos677NearlyCRT.IsPrime r → r ≠ q → ¬ (r ∣ (m + i) ∧ r ∣ (n + i)) :=
  Erdos677NearlyCRT.prime_power_shift_no_fixed_point hq hshift

/-! ## 3. Valuation Spectrum & Ratio-GCD Master Law -/

theorem erdos_677_of_m_le_gcd_D_L0 {m n k M : Nat} (hnm : n < m)
    (hmM : m ≤ M) (hMlt : M < Nat.gcd (m - n) (Erdos677.L (k - 1) 0)) :
    False := by
  rw [← valSpecBlockLcm_eq_L] at hMlt
  exact Erdos677ValuationSpectrumD.kill_of_m_le_gcd_D_L0 hnm hmM hMlt

/-! ## 4. Exact Shift-Window Divisibility Sandwich & Power Bound -/

theorem lcm_dvd_shift_window {m n k : Nat} (hk : 1 ≤ k) (hmn : n + k ≤ m)
    (heq : Erdos677.L k m = Erdos677.L k n) :
    Erdos677.L k m ∣ Erdos677.L (2 * k - 1) (m - n - k) := by
  rw [← smallGapLcmRange_eq_L, ← smallGapLcmRange_eq_L] at heq
  rw [← smallGapLcmRange_eq_L, ← smallGapLcmRange_eq_L]
  exact Erdos677SmallRelativeGap.lcmRange_dvd_shift_window hk hmn heq

theorem shift_window_power_bound {m n k : Nat} (hk : 2 ≤ k) (hmn : n + k ≤ m)
    (heq : Erdos677.L k m = Erdos677.L k n) :
    Erdos677SmallRelativeGap.fact (2 * k - 1) * m ^ k <
      Erdos677.L (2 * k - 1) 0 * Erdos677SmallRelativeGap.fact (k - 1) * (m - n) ^ (2 * k - 1) := by
  rw [← smallGapLcmRange_eq_L, ← smallGapLcmRange_eq_L] at heq
  rw [← smallGapLcmRange_eq_L]
  exact Erdos677SmallRelativeGap.shift_window_power_bound hk hmn heq

/-! ## 5. Minimal-Smooth-LCM Family (`L_k(m)_{≤k} = L_k(0)`) -/

theorem minimal_smooth_ratio_bound {m n k : Nat} (hk : k ≥ 1) (hmn : n ≤ m)
    (heq : Erdos677.L k m = Erdos677.L k n)
    (hms : Erdos677MinimalSmoothLCM.MinimalSmoothLCM m k) :
    (m + k) ^ k * k ≤ (n + k) ^ k * Erdos677.L k 0 := by
  rw [← minimalSmoothLk_eq_L, ← minimalSmoothLk_eq_L] at heq
  rw [← minimalSmoothLk_eq_L]
  exact Erdos677MinimalSmoothLCM.minimal_smooth_ratio_bound hk hmn heq hms

theorem minimal_smooth_shift_floor {m n k : Nat} (hk : k ≥ 2) (hmn : m ≥ n + k)
    (heq : Erdos677.L k m = Erdos677.L k n)
    (hms : Erdos677MinimalSmoothLCM.MinimalSmoothLCM m k) :
    (m + 1) ^ k < (m - n) ^ (2 * k - 1) := by
  rw [← minimalSmoothLk_eq_L, ← minimalSmoothLk_eq_L] at heq
  exact (Erdos677MinimalSmoothLCM.zero_loss_shift_lower_bound hk hmn heq hms).2.2

theorem erdos_677_k3_minimal_smooth {m n : Nat} (hmn : m ≥ n + 3)
    (hms_m : Erdos677MinimalSmoothLCM.MinimalSmoothLCM m 3)
    (hms_n : Erdos677MinimalSmoothLCM.MinimalSmoothLCM n 3) :
    Erdos677.L 3 m ≠ Erdos677.L 3 n := by
  intro heq
  rw [← minimalSmoothLk_eq_L, ← minimalSmoothLk_eq_L] at heq
  exact Erdos677MinimalSmoothLCM.no_collision_k3 hmn heq hms_m hms_n

/-! ## 6. Bilu-Tichy Non-Standard-Pair Obstruction (All `k ≥ 3`) & Finiteness Bridge -/

theorem not_bilu_tichy_standard_pair_all_k_ge_3 {k A B : Nat}
    (hk : 3 ≤ k) (hAB : B < A) :
    ¬ Erdos677BiluTichy.IsBiluTichyComposition k A B :=
  Erdos677BiluTichy.not_bilu_tichy_standard_pair_all_k_ge_3 hk hAB

theorem erdos677_fixed_k_finiteness_bridge
    (k M_k : Nat) (hk : 3 ≤ k)
    (Counterexample : Nat → Nat → Prop)
    (hReduction : ∀ m n, Counterexample m n →
      ∃ A B, 1 ≤ B ∧ B < A ∧ A ≤ M_k ∧
        (B : Int) * Erdos677BiluTichy.P k m = (A : Int) * Erdos677BiluTichy.P k n)
    (hBiluTichy : ∀ A B, 1 ≤ B → B < A → ¬ Erdos677BiluTichy.IsBiluTichyComposition k A B →
      Erdos677BiluTichy.IsFinitePairSet
        (fun m n => (B : Int) * Erdos677BiluTichy.P k m = (A : Int) * Erdos677BiluTichy.P k n)) :
    Erdos677BiluTichy.IsFinitePairSet Counterexample :=
  Erdos677BiluTichy.erdos677_fixed_k_finiteness_bridge k M_k hk Counterexample hReduction hBiluTichy

end Erdos677Tier1V2
