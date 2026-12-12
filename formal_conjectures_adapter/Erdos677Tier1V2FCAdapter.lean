import FormalConjecturesForMathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Order.Interval.Finset.Nat
import Erdos677Tier1V2MathlibBridge

/-!
# Direct FormalConjectures adapter (Erdős #677, Tier 1 v2)

Unlike `../mathlib_bridge`, this file does NOT define `lcmInterval` locally: it uses
`Finset.lcmInterval` imported from `FormalConjecturesForMathlib.Algebra.GCDMonoid.Finset`
(`def Finset.lcmInterval (n k : α) : α := (Finset.Ioc n (n + k)).lcm id`).
Statements are in the exact shape of `FormalConjectures/ErdosProblems/677.lean`.

Scope: verified PARTIAL results only (k = 1, 2, 4, adjacent blocks). Not a proof of `erdos_677`.
NOTE: `FormalConjectures` tracks a newer Lean/Mathlib than the Init-only core (4.14.0); this adapter
is meant to be dropped into a FormalConjectures checkout (see README). It was type-checked here
against Mathlib v4.14.0 with a ℕ-specialized shim of `Finset.lcmInterval`
(`formal_conjectures_adapter/fc_shim_check/`; the generic `[CommSemiring α]` signature needs a newer
Mathlib), NOT against the live FormalConjectures repository. Re-check it there before relying on it.
-/

namespace Erdos677Tier1V2FCAdapter

theorem L_eq_fc_lcmInterval (n k : ℕ) :
    Erdos677.L k n = Finset.lcmInterval n k :=
  Erdos677Tier1V2MathlibBridge.L_eq_finset_lcm n k

theorem erdos_677_k1_fc (m n : ℕ) (hmn : m ≥ n + 1) :
    Finset.lcmInterval m 1 ≠ Finset.lcmInterval n 1 := by
  rw [← L_eq_fc_lcmInterval, ← L_eq_fc_lcmInterval]
  exact Erdos677Tier1.erdos_677_k1 hmn

theorem erdos_677_k2_fc (m n : ℕ) (hmn : m ≥ n + 2) :
    Finset.lcmInterval m 2 ≠ Finset.lcmInterval n 2 := by
  rw [← L_eq_fc_lcmInterval, ← L_eq_fc_lcmInterval]
  exact Erdos677Tier1.erdos_677_k2 (by omega)

theorem erdos_677_k4_fc (m n : ℕ) (hmn : m ≥ n + 4) :
    Finset.lcmInterval m 4 ≠ Finset.lcmInterval n 4 := by
  rw [← L_eq_fc_lcmInterval, ← L_eq_fc_lcmInterval]
  exact Erdos677Tier1.erdos_677_k4 m n hmn

theorem erdos_677_adjacent_all_k_fc (n k : ℕ) (hk : k > 0) :
    Finset.lcmInterval (n + k) k ≠ Finset.lcmInterval n k := by
  rw [← L_eq_fc_lcmInterval, ← L_eq_fc_lcmInterval]
  exact Erdos677Tier1.erdos_677_adjacent_all_k hk

end Erdos677Tier1V2FCAdapter
