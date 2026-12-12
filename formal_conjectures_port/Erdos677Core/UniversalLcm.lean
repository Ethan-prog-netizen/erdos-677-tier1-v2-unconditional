import Erdos677Core.Basic

/-!
# Universal Property of Block LCM `L k n` (Pure `Init`, Lean 4.14.0)

Establishes the exact divisibility characterization of `Erdos677Core.L k n` as the least common
multiple of the half-open interval `(n, n + k]`, enabling a 5-line `Nat.dvd_antisymm` bridge
to Mathlib's `(Finset.Ioc n (n + k)).lcm id` (`FormalConjectures`'s `Finset.lcmInterval n k`).
-/

namespace Erdos677Core

/-- Every integer `x` with `n < x ≤ n + k` divides `L k n`. -/
theorem dvd_L_of_Ioc {k n x : Nat} (hlo : n < x) (hhi : x ≤ n + k) : x ∣ L k n := by
  have h1 : 1 ≤ x - n := by omega
  have h2 : x - n ≤ k := by omega
  have h3 : n + (x - n) = x := by omega
  have hdvd := dvd_L_of_mem (k := k) (n := n) (i := x - n) h1 h2
  rwa [h3] at hdvd

/-- Universal property of `L k n`: if every `x ∈ (n, n + k]` divides `M`, then `L k n ∣ M`. -/
theorem L_dvd_of_forall_Ioc {k n M : Nat}
    (h : ∀ x, n < x → x ≤ n + k → x ∣ M) : L k n ∣ M := by
  induction k with
  | zero =>
    exact Nat.one_dvd M
  | succ k ih =>
    simp only [L]
    apply Nat.lcm_dvd
    · exact ih (fun x hlo hhi => h x hlo (by omega))
    · exact h (n + k + 1) (by omega) (by omega)

/-- Exact universal characterization of `L k n` as the least common multiple of `(n, n + k]`. -/
theorem L_dvd_iff {k n M : Nat} :
    L k n ∣ M ↔ ∀ x, n < x → x ≤ n + k → x ∣ M :=
  ⟨fun hL _ hlo hhi => Nat.dvd_trans (dvd_L_of_Ioc hlo hhi) hL, L_dvd_of_forall_Ioc⟩

end Erdos677Core
