import FormalConjecturesForMathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Ring.Nat
import Mathlib.Order.Interval.Finset.Nat
import Erdos677Core
import Erdos677K3K4.K4

/-!
# Direct FormalConjectures adapter (Erdős #677) — compiled inside a formal-conjectures checkout

Uses `Finset.lcmInterval` imported from `FormalConjecturesForMathlib.Algebra.GCDMonoid.Finset`
(no local redefinition). The dependency-free core (`Erdos677Core`, ported to Lean 4.33.1) is
imported as a separate library. PARTIAL results only; not a proof of `erdos_677`.
-/

namespace Erdos677Tier1FCAdapter

theorem L_eq_fc_lcmInterval (n k : ℕ) :
    Erdos677Core.L k n = Finset.lcmInterval n k := by
  unfold Finset.lcmInterval
  apply Nat.dvd_antisymm
  · exact Erdos677Core.L_dvd_of_forall_Ioc fun x hlo hhi =>
      Finset.dvd_lcm (Finset.mem_Ioc.mpr ⟨hlo, hhi⟩)
  · exact Finset.lcm_dvd fun x hx => by
      rcases Finset.mem_Ioc.mp hx with ⟨hlo, hhi⟩
      exact Erdos677Core.dvd_L_of_Ioc hlo hhi

theorem erdos_677_k1_fc (m n : ℕ) (hmn : m ≥ n + 1) :
    Finset.lcmInterval m 1 ≠ Finset.lcmInterval n 1 := by
  rw [← L_eq_fc_lcmInterval, ← L_eq_fc_lcmInterval]
  exact Erdos677Core.erdos_677_k1 hmn

theorem erdos_677_k2_fc (m n : ℕ) (hmn : m ≥ n + 2) :
    Finset.lcmInterval m 2 ≠ Finset.lcmInterval n 2 := by
  rw [← L_eq_fc_lcmInterval, ← L_eq_fc_lcmInterval]
  exact Erdos677Core.erdos_677_k2 (by omega)

theorem erdos_677_adjacent_all_k_fc (n k : ℕ) (hk : k > 0) :
    Finset.lcmInterval (n + k) k ≠ Finset.lcmInterval n k := by
  rw [← L_eq_fc_lcmInterval, ← L_eq_fc_lcmInterval]
  exact Erdos677Core.erdos_677_adjacent_all_k hk

theorem erdos_677_of_large_shift_fc (m n k : ℕ) (hk : k > 0) (hlarge : k * (n + k) < m + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  rw [← L_eq_fc_lcmInterval, ← L_eq_fc_lcmInterval]
  exact Erdos677Core.erdos_677_of_large_shift hk hlarge

theorem erdos_677_linear_shift_C2_fc (m n k : ℕ) (hk : 432 ≤ k) (hmn : m ≥ n + k)
    (hD : m - n ≤ 2 * k) (hm_lo : k ^ 8 < m + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  rw [← L_eq_fc_lcmInterval, ← L_eq_fc_lcmInterval]
  exact Erdos677Core.erdos_677_linear_shift_C2 hk hmn hD hm_lo

theorem L_four_eq_L4 (m : ℕ) : Erdos677Core.L 4 m = Erdos677K3K4.L4 m := by
  have h1 : Erdos677Core.L 1 m = m + 1 := Erdos677Core.L_one m
  change Nat.lcm (Nat.lcm (Nat.lcm (Erdos677Core.L 1 m) (m + 1 + 1)) (m + 2 + 1)) (m + 3 + 1) =
         Nat.lcm (Nat.lcm (Nat.lcm (m + 1) (m + 2)) (m + 3)) (m + 4)
  rw [h1]

/-- k = 4, overlapping blocks allowed (`m ≥ n + 2`). -/
theorem erdos_677_k4_strong_fc (m n : ℕ) (hmn : m ≥ n + 2) :
    Finset.lcmInterval m 4 ≠ Finset.lcmInterval n 4 := by
  rw [← L_eq_fc_lcmInterval, ← L_eq_fc_lcmInterval, L_four_eq_L4, L_four_eq_L4]
  exact Erdos677K3K4.erdos_677_k4_strong m n hmn

theorem erdos_677_k4_fc (m n : ℕ) (hmn : m ≥ n + 4) :
    Finset.lcmInterval m 4 ≠ Finset.lcmInterval n 4 :=
  erdos_677_k4_strong_fc m n (by omega)

end Erdos677Tier1FCAdapter

#print axioms Erdos677Tier1FCAdapter.L_eq_fc_lcmInterval
#print axioms Erdos677Tier1FCAdapter.erdos_677_k1_fc
#print axioms Erdos677Tier1FCAdapter.erdos_677_k2_fc
#print axioms Erdos677Tier1FCAdapter.erdos_677_adjacent_all_k_fc
#print axioms Erdos677Tier1FCAdapter.erdos_677_of_large_shift_fc
#print axioms Erdos677Tier1FCAdapter.erdos_677_linear_shift_C2_fc
#print axioms Erdos677Tier1FCAdapter.erdos_677_k4_strong_fc
#print axioms Erdos677Tier1FCAdapter.erdos_677_k4_fc
