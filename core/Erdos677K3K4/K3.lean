import Erdos677K3K4.K4Pell

/-!
# Erdős Problem #677 — Exact `p`-adic Reduction & Weierstrass Map for `k = 3`

Pure Lean 4.14.0 (`Init`-only, zero `sorry`, zero custom axioms, zero `native_decide`).

Proves completely from scratch:
1. Exact `2`-adic valuation `v2` and its multiplicative properties (`v2_two_mul`, `v2_mul_odd`).
2. `k3_reduction`: Any solution to `L3 m = L3 n` with `m ≥ n + 3` satisfies:
   - `m % 2 = 1`, `n % 2 = 0`,
   - `u = m + 2 ≥ 5` odd, `v = n + 2 ≥ 2` even, `u ≥ v + 3`,
   - `u * (u * u - 1) = 2 * v * (v * v - 1)`,
   - `4 ∣ v`,
   - exact `2`-adic valuation `v2 (u * u - 1) = v2 v + 1`,
   - exact prime-support equality `∀ p, IsPrime p → (p ∣ u * (u * u - 1) ↔ p ∣ v * (v * v - 1))`.
3. `k3_weierstrass_map`: Setting `z := (u : Int) - 2 * v`, proves `z < 0` (hence `z ≠ 0`) and
   the exact homogenized birational map to the rank-1 Weierstrass elliptic curve
   `E : Y^2 = T^3 - 12*T + 20` (`T = (6v + 4z)/z`, `Y = 6/z`):
   `36 * z = (6 * v + 4 * z)^3 - 12 * (6 * v + 4 * z) * z^2 + 20 * z^3`.
4. `k3_overlap_collision`: Verifies the overlapping collision `L3 3 = L3 2 = 60` (`(u, v) = (5, 4)`).
5. `erdos_677_k3`: Isolates the single classical rank-1 integral-points theorem (`K3CurveHypothesis`)
   as an explicit theorem hypothesis (zero custom axioms!) and derives `L3 m ≠ L3 n` for `m ≥ n + 3`.
-/

namespace Erdos677K3K4

/-! ## Section 1: Exact `2`-adic Valuation `v2` -/

def v2 (n : Nat) : Nat :=
  if h : n > 0 ∧ n % 2 = 0 then
    1 + v2 (n / 2)
  else
    0
termination_by n
decreasing_by omega

theorem v2_of_odd {n : Nat} (hodd : n % 2 = 1) : v2 n = 0 := by
  unfold v2
  have : ¬ (n > 0 ∧ n % 2 = 0) := by omega
  rw [dif_neg this]

theorem v2_two_mul {n : Nat} (hn : 0 < n) : v2 (2 * n) = 1 + v2 n := by
  conv => lhs; unfold v2
  have hcond : 2 * n > 0 ∧ (2 * n) % 2 = 0 := by omega
  rw [dif_pos hcond]
  have hdiv : (2 * n) / 2 = n := by omega
  rw [hdiv]

theorem v2_mul_odd {a b : Nat} (ha : 0 < a) (hb : b % 2 = 1) : v2 (a * b) = v2 a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases hev : a % 2 = 0
    · have ha2 : a = 2 * (a / 2) := by omega
      have hpos : 0 < a / 2 := by omega
      have hlt : a / 2 < a := by omega
      have hmul : a * b = 2 * ((a / 2) * b) := by rw [← Nat.mul_assoc, ← ha2]
      have hpos2 : 0 < (a / 2) * b := Nat.mul_pos hpos (by omega)
      rw [hmul, v2_two_mul hpos2, ih (a / 2) hlt hpos]
      conv => rhs; rw [ha2, v2_two_mul hpos]
    · have hodd_a : a % 2 = 1 := by omega
      have hodd_ab : (a * b) % 2 = 1 := by
        rw [Nat.mul_mod, hodd_a, hb]
      rw [v2_of_odd hodd_ab, v2_of_odd hodd_a]

theorem v2_odd_mul {a b : Nat} (ha : a % 2 = 1) (hb : 0 < b) : v2 (a * b) = v2 b := by
  rw [Nat.mul_comm, v2_mul_odd hb ha]

/-! ## Section 2: Algebraic Identity `(m+1)(m+2)(m+3) = u(u^2 - 1)` -/

theorem prod3_eq_u_mul_sq_sub_one (m : Nat) :
    (m + 1) * (m + 2) * (m + 3) = (m + 2) * ((m + 2) * (m + 2) - 1) := by
  have h1 : (m + 1) * (m + 3) = (m + 2) * (m + 2) - 1 := by
    have hA : (m + 1) * (m + 3) = m * m + 4 * m + 3 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]; omega
    have hB : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega
  calc (m + 1) * (m + 2) * (m + 3)
      = (m + 2) * (m + 1) * (m + 3) := by rw [Nat.mul_comm (m + 1) (m + 2)]
    _ = (m + 2) * ((m + 1) * (m + 3)) := Nat.mul_assoc _ _ _
    _ = (m + 2) * ((m + 2) * (m + 2) - 1) := by rw [h1]

theorem odd_sq_sub_one_mod8 {u : Nat} (hodd : u % 2 = 1) : (u * u - 1) % 8 = 0 := by
  have hu : u = 2 * (u / 2) + 1 := by omega
  let q := u / 2
  have hsq : u * u - 1 = 4 * (q * (q + 1)) := by
    have h1 : u * u = 4 * (q * q) + 4 * q + 1 := by
      have : u = 2 * q + 1 := hu
      rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have h22 : 2 * q * (2 * q) = 4 * (q * q) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc q 2, Nat.mul_comm q 2, Nat.mul_assoc, ← Nat.mul_assoc 2 2]
      omega
    have h2 : 4 * (q * (q + 1)) = 4 * (q * q) + 4 * q := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
    omega
  rw [hsq]
  have heven : (q * (q + 1)) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · rw [Nat.mul_mod, h]; simp
    · rw [Nat.mul_mod, Nat.add_mod, h]
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero heven
  rw [hk, ← Nat.mul_assoc]
  exact Nat.mul_mod_right 8 k

theorem even_sq_sub_one_odd {v : Nat} (hv2 : 2 ≤ v) (hev : v % 2 = 0) :
    (v * v - 1) % 2 = 1 := by
  have hvsq : 4 ≤ v * v := Nat.mul_le_mul hv2 hv2
  have hmod : (v * v) % 2 = 0 := by rw [Nat.mul_mod, hev]
  omega

/-! ## Section 3: Complete Exact `p`-adic Reduction for `k = 3` -/

theorem k3_reduction {m n : Nat} (hgt : n < m) (heq : L3 m = L3 n) :
    let u : Nat := m + 2
    let v : Nat := n + 2
    m % 2 = 1 ∧ n % 2 = 0 ∧
    u % 2 = 1 ∧ v % 2 = 0 ∧ 4 ∣ v ∧
    u * (u * u - 1) = 2 * v * (v * v - 1) ∧
    v2 (u * u - 1) = v2 v + 1 ∧
    (∀ p : Nat, IsPrime p → (p ∣ u * (u * u - 1) ↔ p ∣ v * (v * v - 1))) := by
  have hm := L3_exact m
  have hn := L3_exact n
  have hprod_lt : (n + 1) * (n + 2) * (n + 3) < (m + 1) * (m + 2) * (m + 3) := by
    have h1 : (n + 1) * (n + 2) < (m + 1) * (m + 2) :=
      Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
    exact Nat.mul_lt_mul_of_lt_of_le h1 (by omega) (by omega)
  have hm_odd : m % 2 = 1 := by
    by_cases h : m % 2 = 1
    · exact h
    · exfalso
      rw [if_neg h, heq] at hm
      by_cases hn1 : n % 2 = 1
      · rw [if_pos hn1] at hn; omega
      · rw [if_neg hn1] at hn; omega
  have hn_even : n % 2 = 0 := by
    by_cases h : n % 2 = 1
    · exfalso
      rw [if_pos hm_odd, heq] at hm
      rw [if_pos h] at hn
      omega
    · omega
  have hcurve_prod : (m + 1) * (m + 2) * (m + 3) = 2 * ((n + 1) * (n + 2) * (n + 3)) := by
    rw [if_pos hm_odd, heq] at hm
    have hn1 : ¬ n % 2 = 1 := by omega
    rw [if_neg hn1, Nat.one_mul] at hn
    rw [← hm, ← hn]
  let u : Nat := m + 2
  let v : Nat := n + 2
  have hu_odd : u % 2 = 1 := by omega
  have hv_even : v % 2 = 0 := by omega
  have hcurve : u * (u * u - 1) = 2 * v * (v * v - 1) := by
    have h1 := prod3_eq_u_mul_sq_sub_one m
    have h2 := prod3_eq_u_mul_sq_sub_one n
    rw [h1, h2] at hcurve_prod
    rw [Nat.mul_assoc 2 v (v * v - 1)]
    exact hcurve_prod
  have hv_sq_odd : (v * v - 1) % 2 = 1 := even_sq_sub_one_odd (by omega) hv_even
  have h4_dvd_v : 4 ∣ v := by
    have h8u : 8 ∣ (u * u - 1) := Nat.dvd_of_mod_eq_zero (odd_sq_sub_one_mod8 hu_odd)
    have h8prod : 8 ∣ 2 * v * (v * v - 1) := by
      rw [← hcurve]
      exact Nat.dvd_trans h8u (Nat.dvd_mul_left (u * u - 1) u)
    have h4prod : 4 ∣ v * (v * v - 1) := by
      obtain ⟨c, hc⟩ := h8prod
      refine ⟨c, ?_⟩
      rw [Nat.mul_assoc 2 v (v * v - 1)] at hc
      omega
    have hcop : Nat.gcd (v * v - 1) 4 = 1 := by
      rw [Nat.gcd_comm]
      have h2 : Nat.gcd 4 (v * v - 1) ∣ 4 := Nat.gcd_dvd_left _ _
      have hodd_d : (Nat.gcd 4 (v * v - 1)) % 2 = 1 := by
        have hdvd := Nat.gcd_dvd_right 4 (v * v - 1)
        obtain ⟨k, hk⟩ := hdvd
        have hprod : ((Nat.gcd 4 (v * v - 1)) * k) % 2 = 1 := hk ▸ hv_sq_odd
        rw [Nat.mul_mod] at hprod
        rcases Nat.mod_two_eq_zero_or_one (Nat.gcd 4 (v * v - 1)) with h0 | h1
        · rw [h0] at hprod; simp at hprod
        · exact h1
      have hle : Nat.gcd 4 (v * v - 1) ≤ 4 := Nat.le_of_dvd (by decide) h2
      have hmod4 : 4 % Nat.gcd 4 (v * v - 1) = 0 := Nat.mod_eq_zero_of_dvd h2
      have hpos : 0 < Nat.gcd 4 (v * v - 1) := Nat.pos_of_dvd_of_pos h2 (by decide)
      have hcases : Nat.gcd 4 (v * v - 1) = 1 ∨ Nat.gcd 4 (v * v - 1) = 2 ∨
                    Nat.gcd 4 (v * v - 1) = 3 ∨ Nat.gcd 4 (v * v - 1) = 4 := by omega
      rcases hcases with h | h | h | h
      · exact h
      · rw [h] at hodd_d; exact absurd hodd_d (by decide)
      · rw [h] at hmod4; exact absurd hmod4 (by decide)
      · rw [h] at hodd_d; exact absurd hodd_d (by decide)
    have h4prod' : 4 ∣ (v * v - 1) * v := by rw [Nat.mul_comm]; exact h4prod
    exact coprime_dvd_mul_right (by rw [Nat.gcd_comm]; exact hcop) h4prod'
  have hv2_eq : v2 (u * u - 1) = v2 v + 1 := by
    have hu_sq_pos : 0 < u * u - 1 := by
      have : 9 ≤ u * u := Nat.mul_le_mul (by omega : 3 ≤ u) (by omega : 3 ≤ u)
      omega
    have hv_pos : 0 < v := by omega
    have hL : v2 (u * (u * u - 1)) = v2 (u * u - 1) := v2_odd_mul hu_odd hu_sq_pos
    have hR : v2 (2 * v * (v * v - 1)) = 1 + v2 v := by
      rw [v2_mul_odd (by omega : 0 < 2 * v) hv_sq_odd, v2_two_mul hv_pos]
    have heqv := congrArg v2 hcurve
    rw [hL, hR] at heqv
    omega
  have hrad : ∀ p : Nat, IsPrime p → (p ∣ u * (u * u - 1) ↔ p ∣ v * (v * v - 1)) := by
    intro p hp
    constructor
    · intro hpu
      rw [hcurve, Nat.mul_assoc 2 v (v * v - 1)] at hpu
      rcases hp.dvd_mul hpu with hp2 | hpv
      · have hp_eq2 : p = 2 := by
          have hle := Nat.le_of_dvd (by decide) hp2
          have hge := hp.1
          omega
        subst hp_eq2
        exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hv_even) (Nat.dvd_mul_right v (v * v - 1))
      · exact hpv
    · intro hpv
      rw [hcurve, Nat.mul_assoc 2 v (v * v - 1)]
      exact Nat.dvd_trans hpv (Nat.dvd_mul_left (v * (v * v - 1)) 2)
  exact ⟨hm_odd, hn_even, hu_odd, hv_even, h4_dvd_v, hcurve, hv2_eq, hrad⟩

/-! ## Section 4: Exact Homogenized Weierstrass Map to `E : Y^2 = T^3 - 12*T + 20` -/

/-- Pure polynomial identity linking `u^3 - u = 2(v^3 - v)` to the homogenized
    Weierstrass cubic `36 * z = (6v + 4z)^3 - 12(6v + 4z)z^2 + 20z^3` with `z = u - 2v`. -/
theorem weierstrass_poly_identity (v z : Int) :
    (6 * v + 4 * z) * (6 * v + 4 * z) * (6 * v + 4 * z) -
    12 * (6 * v + 4 * z) * (z * z) + 20 * (z * z * z) - 36 * z =
    36 * ((2 * v + z) * ((2 * v + z) * (2 * v + z) - 1) - 2 * v * (v * v - 1)) := by
  have hsq1 : (6 * v + 4 * z) * (6 * v + 4 * z) = 36 * (v * v) + 48 * (v * z) + 16 * (z * z) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have a1 : 6 * v * (6 * v) = 36 * (v * v) := by
      rw [Int.mul_assoc, ← Int.mul_assoc v 6, Int.mul_comm v 6, Int.mul_assoc, ← Int.mul_assoc 6 6]; rfl
    have a2 : 6 * v * (4 * z) = 24 * (v * z) := by
      rw [Int.mul_assoc, ← Int.mul_assoc v 4, Int.mul_comm v 4, Int.mul_assoc, ← Int.mul_assoc 6 4]; rfl
    have a3 : 4 * z * (6 * v) = 24 * (v * z) := by
      rw [Int.mul_assoc, ← Int.mul_assoc z 6, Int.mul_comm z 6, Int.mul_assoc, ← Int.mul_assoc 4 6,
          Int.mul_comm z v]; rfl
    have a4 : 4 * z * (4 * z) = 16 * (z * z) := by
      rw [Int.mul_assoc, ← Int.mul_assoc z 4, Int.mul_comm z 4, Int.mul_assoc, ← Int.mul_assoc 4 4]; rfl
    rw [a1, a2, a3, a4]; omega
  have hcube1 : (6 * v + 4 * z) * (6 * v + 4 * z) * (6 * v + 4 * z) =
      216 * (v * v * v) + 432 * (v * v * z) + 288 * (v * z * z) + 64 * (z * z * z) := by
    rw [hsq1, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have b1 : 36 * (v * v) * (6 * v) = 216 * (v * v * v) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (v * v) 6, Int.mul_comm (v * v) 6, Int.mul_assoc,
          ← Int.mul_assoc 36 6]; rfl
    have b2 : 36 * (v * v) * (4 * z) = 144 * (v * v * z) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (v * v) 4, Int.mul_comm (v * v) 4, Int.mul_assoc,
          ← Int.mul_assoc 36 4]; rfl
    have b3 : 48 * (v * z) * (6 * v) = 288 * (v * v * z) := by
      have hv : v * z * v = v * v * z := by
        rw [Int.mul_assoc, Int.mul_comm z v, ← Int.mul_assoc]
      rw [Int.mul_assoc, ← Int.mul_assoc (v * z) 6, Int.mul_comm (v * z) 6, Int.mul_assoc,
          ← Int.mul_assoc 48 6, hv]; rfl
    have b4 : 48 * (v * z) * (4 * z) = 192 * (v * z * z) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (v * z) 4, Int.mul_comm (v * z) 4, Int.mul_assoc,
          ← Int.mul_assoc 48 4]; rfl
    have b5 : 16 * (z * z) * (6 * v) = 96 * (v * z * z) := by
      have hz : z * z * v = v * z * z := by
        rw [Int.mul_comm (z * z) v, ← Int.mul_assoc]
      rw [Int.mul_assoc, ← Int.mul_assoc (z * z) 6, Int.mul_comm (z * z) 6, Int.mul_assoc,
          ← Int.mul_assoc 16 6, hz]; rfl
    have b6 : 16 * (z * z) * (4 * z) = 64 * (z * z * z) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (z * z) 4, Int.mul_comm (z * z) 4, Int.mul_assoc,
          ← Int.mul_assoc 16 4]; rfl
    rw [b1, b2, b3, b4, b5, b6]; omega
  have hmid : 12 * (6 * v + 4 * z) * (z * z) = 72 * (v * z * z) + 48 * (z * z * z) := by
    rw [Int.mul_add, Int.add_mul]
    have c1 : 12 * (6 * v) * (z * z) = 72 * (v * z * z) := by
      rw [← Int.mul_assoc 12 6 v, Int.mul_assoc (12 * 6) v, ← Int.mul_assoc v z z]; rfl
    have c2 : 12 * (4 * z) * (z * z) = 48 * (z * z * z) := by
      rw [← Int.mul_assoc 12 4 z, Int.mul_assoc (12 * 4) z, ← Int.mul_assoc z z z]; rfl
    rw [c1, c2]
  have hsq2 : (2 * v + z) * (2 * v + z) = 4 * (v * v) + 4 * (v * z) + z * z := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have d1 : 2 * v * (2 * v) = 4 * (v * v) := by
      rw [Int.mul_assoc, ← Int.mul_assoc v 2, Int.mul_comm v 2, Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
    have d2 : 2 * v * z = 2 * (v * z) := Int.mul_assoc 2 v z
    have d3 : z * (2 * v) = 2 * (v * z) := by
      rw [← Int.mul_assoc, Int.mul_comm z 2, Int.mul_assoc, Int.mul_comm z v]
    rw [d1, d2, d3]; omega
  have hcube2 : (2 * v + z) * ((2 * v + z) * (2 * v + z) - 1) =
      8 * (v * v * v) + 12 * (v * v * z) + 6 * (v * z * z) + z * z * z - 2 * v - z := by
    rw [Int.mul_sub, Int.mul_one, hsq2, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have e1 : 2 * v * (4 * (v * v)) = 8 * (v * v * v) := by
      rw [Int.mul_assoc, ← Int.mul_assoc v 4, Int.mul_comm v 4, Int.mul_assoc,
          ← Int.mul_assoc 2 4, ← Int.mul_assoc v v v]; rfl
    have e2 : 2 * v * (4 * (v * z)) = 8 * (v * v * z) := by
      rw [Int.mul_assoc, ← Int.mul_assoc v 4, Int.mul_comm v 4, Int.mul_assoc,
          ← Int.mul_assoc 2 4, ← Int.mul_assoc v v z]; rfl
    have e3 : 2 * v * (z * z) = 2 * (v * z * z) := by
      rw [Int.mul_assoc 2 v (z * z), ← Int.mul_assoc v z z]
    have e4 : z * (4 * (v * v)) = 4 * (v * v * z) := by
      rw [← Int.mul_assoc, Int.mul_comm z 4, Int.mul_assoc, Int.mul_comm z (v * v)]
    have e5 : z * (4 * (v * z)) = 4 * (v * z * z) := by
      rw [← Int.mul_assoc, Int.mul_comm z 4, Int.mul_assoc, Int.mul_comm z (v * z)]
    have e6 : z * (z * z) = z * z * z := (Int.mul_assoc z z z).symm
    rw [e1, e2, e3, e4, e5, e6]; omega
  have hrhs2 : 2 * v * (v * v - 1) = 2 * (v * v * v) - 2 * v := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc 2 v, ← Int.mul_assoc v v v]
  rw [hcube1, hmid, hcube2, hrhs2]
  omega

/-- Every positive integer solution to `u(u^2 - 1) = 2v(v^2 - 1)` with `v ≥ 2` satisfies
    `z = u - 2v < 0` (hence `z ≠ 0`) and maps to the Weierstrass cubic `Y^2 = T^3 - 12*T + 20`. -/
theorem k3_weierstrass_map {u v : Nat} (hv : 2 ≤ v)
    (hcurve : u * (u * u - 1) = 2 * v * (v * v - 1)) :
    let z : Int := (u : Int) - 2 * (v : Int)
    z < 0 ∧
    36 * z = (6 * (v : Int) + 4 * z) * (6 * (v : Int) + 4 * z) * (6 * (v : Int) + 4 * z) -
             12 * (6 * (v : Int) + 4 * z) * (z * z) + 20 * (z * z * z) := by
  have hu_lt_2v : u < 2 * v := by
    by_cases h : u < 2 * v
    · exact h
    · exfalso
      have hge : 2 * v ≤ u := by omega
      have hsq_ge : (2 * v) * (2 * v) ≤ u * u := Nat.mul_le_mul hge hge
      have h2v_sq : (2 * v) * (2 * v) = 4 * (v * v) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc v 2, Nat.mul_comm v 2, Nat.mul_assoc, ← Nat.mul_assoc 2 2]
      have hsub_ge : 4 * (v * v) - 1 ≤ u * u - 1 := by omega
      have hprod_ge : (2 * v) * (4 * (v * v) - 1) ≤ u * (u * u - 1) :=
        Nat.mul_le_mul hge hsub_ge
      rw [hcurve] at hprod_ge
      have hvsq : 4 ≤ v * v := Nat.mul_le_mul hv hv
      have hlt_fac : v * v - 1 < 4 * (v * v) - 1 := by omega
      have hlt_prod : 2 * v * (v * v - 1) < 2 * v * (4 * (v * v) - 1) :=
        Nat.mul_lt_mul_of_pos_left hlt_fac (by omega)
      omega
  have hz_neg : (u : Int) - 2 * (v : Int) < 0 := by omega
  have hu_ge1 : 1 ≤ u := by
    by_cases hu0 : u = 0
    · subst hu0
      have hvsq : 4 ≤ v * v := Nat.mul_le_mul hv hv
      have hpos : 0 < 2 * v * (v * v - 1) := Nat.mul_pos (by omega) (by omega)
      simp at hcurve; omega
    · omega
  have hcurve_I : (u : Int) * ((u : Int) * (u : Int) - 1) =
      2 * (v : Int) * ((v : Int) * (v : Int) - 1) := by
    have hu_sq : 1 ≤ u * u := Nat.mul_le_mul hu_ge1 hu_ge1
    have hv_sq : 1 ≤ v * v := Nat.le_trans (by decide : 1 ≤ 2 * 2) (Nat.mul_le_mul hv hv)
    have hI : ((u * (u * u - 1) : Nat) : Int) = ((2 * v * (v * v - 1) : Nat) : Int) := congrArg Int.ofNat hcurve
    rw [Int.ofNat_mul, Int.ofNat_sub hu_sq, Int.ofNat_mul,
        Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_sub hv_sq, Int.ofNat_mul] at hI
    exact hI
  refine ⟨hz_neg, ?_⟩
  let z : Int := (u : Int) - 2 * (v : Int)
  have hu_eq : (2 * (v : Int) + z) = (u : Int) := by omega
  have hid := weierstrass_poly_identity (v : Int) z
  rw [hu_eq, hcurve_I, Int.sub_self, Int.mul_zero] at hid
  exact (Int.sub_eq_zero.mp hid).symm

/-! ## Section 5: Overlapping Collision & Isolated Rank-1 Curve Theorem for `k = 3` -/

/-- The unique overlapping `k = 3` collision `(m, n) = (3, 2)` (`lcm(4,5,6) = lcm(3,4,5) = 60`),
    corresponding to the integral point `(u, v) = (5, 4)` (`T = -4, Y = -2`) on `E`. -/
theorem k3_overlap_collision :
    L3 3 = 60 ∧ L3 2 = 60 ∧ 5 * (5 * 5 - 1) = 2 * 4 * (4 * 4 - 1) := by
  decide

/-- **Isolated Classical Arithmetic Hypothesis for `k = 3`:**
    Because `E : Y^2 = T^3 - 12*T + 20` has positive Mordell–Weil rank (`≥ 1`; e.g.,
    `P = (-2, -6)` has infinite order with `6P = (-4, 2)` corresponding to `(u, v) = (5, 4)`),
    classifying the integral points of `u(u^2 - 1) = 2v(v^2 - 1)` requires an external
    Baker / elliptic-logarithm / cubic Thue–Mahler theorem. We isolate that single statement
    here as an explicit hypothesis rather than introducing any custom `axiom`. -/
def K3CurveHypothesis : Prop :=
  ∀ u v : Nat, u ≥ v + 3 → v ≥ 2 → u * (u * u - 1) ≠ 2 * v * (v * v - 1)

/-- **Erdős Problem #677 for `k = 3`** (unconditional `p`-adic reduction + explicit isolated
    rank-1 integral-points hypothesis `K3CurveHypothesis`). -/
theorem erdos_677_k3 (h_curve : K3CurveHypothesis) (m n : Nat) (hmn : m ≥ n + 3) :
    L3 m ≠ L3 n := by
  intro heq
  obtain ⟨_, _, _, _, _, hcurve, _, _⟩ := k3_reduction (by omega : n < m) heq
  exact h_curve (m + 2) (n + 2) (by omega) (by omega) hcurve

end Erdos677K3K4
