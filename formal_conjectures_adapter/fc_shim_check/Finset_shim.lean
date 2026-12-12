import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Order.Interval.Finset.Nat
namespace Finset
/-- Lean 4.14 / Mathlib v4.14.0 check shim: the ℕ-specialization of formal-conjectures'
    `Finset.lcmInterval (n k : α) : α := (Finset.Ioc n (n + k)).lcm id`.
    (The generic signature `[CommSemiring α] [NormalizedGCDMonoid α]` needs a newer Mathlib.) -/
def lcmInterval (n k : ℕ) : ℕ := (Finset.Ioc n (n + k)).lcm id
end Finset
