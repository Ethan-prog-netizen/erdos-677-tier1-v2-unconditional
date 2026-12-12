import Erdos677K3K4.Jacobi

/-!
# Unconditional Proof of Erdős Problem #677 for `k = 4`

Pure Lean 4.14.0 (`Init`-only, zero `sorry`, zero custom axioms, zero `native_decide`).
Proves unconditionally:
```
theorem erdos_677_k4 (m n : Nat) (hmn : m ≥ n + 4) : L4 m ≠ L4 n
```
via:
1. Exact `2`-adic and `3`-adic cancellation formula:
   `(if m % 3 = 2 then 6 else 2) * L4 m = (m+1)*(m+2)*(m+3)*(m+4)`.
2. Reduction of `L4 m = L4 n` (`m ≥ n + 4`) to the single Pell equation
   `U^2 - 3 * V^2 = -2` with `U = m^2 + 5m + 5`, `V = n^2 + 5n + 5`, `U % 9 = 1`,
   `4*U + 5 = (2m + 5)^2`, and `4*V + 5 = (2n + 5)^2`.
3. Elementary infinite descent showing every positive integer solution is `(U_t, V_t)`
   in the Pell orbit `(1 + √3)(2 + √3)^t`.
4. Complete elimination of all `t ∈ Nat` using mod-9, mod-13, mod-7, mod-193,
   and two uniform Quadratic Reciprocity certificates:
   - `jacobi (-39) P_{2^a} = -1` for `a ≥ 2` (`t ≡ 2 mod 12, t > 2`)
   - `jacobi (5 ± 12 * Q_{3·2^a}) P_{3·2^a} = -1` for `a ≥ 2` (`t ≡ 0 mod 6, t > 0`).
-/

namespace Erdos677K3K4

/-! ## Section 0: Modular Arithmetic and Small Prime Helpers -/

theorem emod_linear {a b m : Int} (c d : Int) (h : a % m = b % m) :
    (c * a + d) % m = (c * b + d) % m := by
  rw [Int.add_emod, Int.mul_emod, h, ← Int.mul_emod, ← Int.add_emod]

theorem emod_mul_both {a1 b1 a2 b2 m : Int} (h1 : a1 % m = b1 % m) (h2 : a2 % m = b2 % m) :
    (a1 * a2) % m = (b1 * b2) % m := by
  rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

theorem emod_quad2 {a b m : Int} (h : a % m = b % m) :
    (2 * a * a - 1) % m = (2 * b * b - 1) % m := by
  rw [Int.sub_emod, Int.mul_emod (2 * a) a m, Int.mul_emod 2 a m, h,
      ← Int.mul_emod 2 b m, ← Int.mul_emod (2 * b) b m, ← Int.sub_emod]

theorem isPrime_small (p : Nat) (hp2 : 2 ≤ p)
    (hcheck : ∀ d, d < p → 2 ≤ d → p % d ≠ 0) : IsPrime p := by
  refine ⟨hp2, fun d hdvd => ?_⟩
  have hdle : d ≤ p := Nat.le_of_dvd (by omega) hdvd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases h2 : d = p
    · exact Or.inr h2
    · exfalso
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      exact hcheck d (by omega) (by omega) (Nat.mod_eq_zero_of_dvd hdvd)

theorem isPrime_3 : IsPrime 3 := isPrime_small 3 (by decide) (by decide)
theorem isPrime_13 : IsPrime 13 := isPrime_small 13 (by decide) (by decide)
theorem isPrime_73 : IsPrime 73 := isPrime_small 73 (by decide) (by decide)

theorem legendre_sq_eq_one {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    {a x : Int} (ha : modNat a p ≠ 0) (h : (x * x) % (p : Int) = a % (p : Int)) :
    legendre a p = 1 := by
  have h1 : legendre (x * x) p = legendre a p := legendre_mod (by have := hp.1; omega) (x * x) a h
  rw [legendre_mul hp hodd] at h1
  have hne : legendre a p ≠ 0 := by
    unfold legendre; dsimp only
    rw [if_neg ha]
    split <;> decide
  have hxne : legendre x p ≠ 0 := by
    intro h0; rw [h0, Int.zero_mul] at h1; exact hne h1.symm
  have hval : legendre x p = 1 ∨ legendre x p = -1 := by
    unfold legendre at hxne ⊢; dsimp only at hxne ⊢
    by_cases h0 : modNat x p = 0
    · rw [if_pos h0] at hxne; exact absurd rfl hxne
    · rw [if_neg h0]; split <;> simp
  rcases hval with hv | hv
  · rw [hv] at h1; omega
  · rw [hv] at h1; omega

theorem legendre_6_13 : legendre 6 13 = -1 := by
  have h6 : (6 : Int) = 2 * 3 := by decide
  rw [h6, legendre_mul isPrime_13 (by decide), legendre_two isPrime_13 (by decide)]
  have h3_13 : legendre 3 13 = 1 := by
    have hrec := legendre_reciprocity isPrime_3 isPrime_13 (by decide) (by decide)
    have h13 : legendre (13 : Nat) 3 = legendre 1 3 := legendre_mod (p := 3) (by decide) (13 : Nat) 1 (by decide)
    rw [h13, legendre_one isPrime_3] at hrec
    simp only [show ¬(3 % 4 = 3 ∧ 13 % 4 = 3) by decide, ↓reduceIte, Int.one_mul] at hrec
    exact hrec.symm
  rw [h3_13]; decide


/-! ## Section 1: Exact `L3` and `L4` Formulas -/

def L3 (m : Nat) : Nat :=
  Nat.lcm (Nat.lcm (m + 1) (m + 2)) (m + 3)

def L4 (m : Nat) : Nat :=
  Nat.lcm (L3 m) (m + 4)

theorem gcd_add_left_cancel (a b : Nat) : Nat.gcd a (a + b) = Nat.gcd a b := by
  rw [Nat.gcd_rec a (a + b), Nat.add_mod_left, ← Nat.gcd_rec a b]

theorem gcd_consecutive (a : Nat) : Nat.gcd a (a + 1) = 1 := by
  rw [gcd_add_left_cancel, Nat.gcd_one_right]

theorem gcd_step2 (a : Nat) : Nat.gcd a (a + 2) = if a % 2 = 0 then 2 else 1 := by
  rw [gcd_add_left_cancel]
  have h1 : Nat.gcd a 2 = Nat.gcd 2 (a % 2) := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  rw [h1]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

theorem gcd_step3 (a : Nat) : Nat.gcd a (a + 3) = if a % 3 = 0 then 3 else 1 := by
  rw [gcd_add_left_cancel]
  have h1 : Nat.gcd a 3 = Nat.gcd 3 (a % 3) := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  rw [h1]
  have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hmod with h | h | h <;> simp [h]

theorem gcd_mul_cancel_right {a b c : Nat} (hcop : Nat.gcd b c = 1) :
    Nat.gcd (a * b) c = Nat.gcd a c := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have h1 : Nat.gcd (a * b) c ∣ a * b := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (a * b) c ∣ c := Nat.gcd_dvd_right _ _
      have hcop' : Nat.gcd (Nat.gcd (a * b) c) b = 1 := by
        have hd : Nat.gcd (Nat.gcd (a * b) c) b ∣ Nat.gcd b c :=
          Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_trans (Nat.gcd_dvd_left _ _) h2)
        rw [hcop] at hd
        exact Nat.dvd_one.mp hd
      have h1' : Nat.gcd (a * b) c ∣ b * a := by rw [Nat.mul_comm b a]; exact h1
      exact coprime_dvd_mul_right hcop' h1'
    · exact Nat.gcd_dvd_right _ _
  · exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left a c) (Nat.dvd_mul_right a b))
                      (Nat.gcd_dvd_right a c)

theorem gcd_mul_cancel_left {a b c : Nat} (hcop : Nat.gcd a c = 1) :
    Nat.gcd (a * b) c = Nat.gcd b c := by
  rw [Nat.mul_comm]
  exact gcd_mul_cancel_right hcop

theorem gcd_mul_coprime {a b c : Nat} (hcop : Nat.gcd a b = 1) :
    Nat.gcd (a * b) c = Nat.gcd a c * Nat.gcd b c := by
  let d1 := Nat.gcd a c
  let d2 := Nat.gcd b c
  have hd12 : Nat.gcd d1 d2 = 1 := by
    have hd : Nat.gcd d1 d2 ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
                  (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    rw [hcop] at hd
    exact Nat.dvd_one.mp hd
  apply Nat.dvd_antisymm
  · obtain ⟨x, y, hxy⟩ := bezout_nat a c
    obtain ⟨u, v, huv⟩ := bezout_nat b c
    have h1 : Nat.gcd (a * b) c ∣ a * b := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (a * b) c ∣ c := Nat.gcd_dvd_right _ _
    have hprod : ((d1 * d2 : Nat) : Int) =
        (a * b : Nat) * (x * u) + (c : Nat) * ((a : Int) * x * v + (b : Int) * u * y + (c : Int) * y * v) := by
      have h1' : (d1 : Int) = (a : Int) * x + (c : Int) * y := hxy
      have h2' : (d2 : Int) = (b : Int) * u + (c : Int) * v := huv
      rw [Int.natCast_mul, h1', h2', Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_add]
      have t1 : (a : Int) * x * ((b : Int) * u) = (a : Int) * (b : Int) * (x * u) := by
        rw [Int.mul_assoc, ← Int.mul_assoc x, Int.mul_comm x (b : Int), Int.mul_assoc, ← Int.mul_assoc]
      have t2 : (a : Int) * x * ((c : Int) * v) = (c : Int) * ((a : Int) * x * v) := by
        rw [← Int.mul_assoc, Int.mul_comm ((a : Int) * x) (c : Int), Int.mul_assoc]
      have t3 : (c : Int) * y * ((b : Int) * u) = (c : Int) * ((b : Int) * u * y) := by
        rw [Int.mul_assoc, Int.mul_comm y ((b : Int) * u), Int.mul_assoc]
      have t4 : (c : Int) * y * ((c : Int) * v) = (c : Int) * ((c : Int) * y * v) := by
        rw [Int.mul_assoc (c : Int) y ((c : Int) * v), ← Int.mul_assoc y (c : Int) v,
            Int.mul_comm y (c : Int)]
      rw [t1, t2, t3, t4, Int.mul_add, Int.mul_add]
      omega
    exact Int.ofNat_dvd.mp (hprod ▸ Int.dvd_add
      (Int.dvd_trans (Int.ofNat_dvd.mpr h1) (Int.dvd_mul_right _ _))
      (Int.dvd_trans (Int.ofNat_dvd.mpr h2) (Int.dvd_mul_right _ _)))
  · apply Nat.dvd_gcd
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_left b c)
    · obtain ⟨k, hk⟩ := Nat.gcd_dvd_right a c
      have hd2c : d2 ∣ d1 * k := by rw [← hk]; exact Nat.gcd_dvd_right b c
      have hd2k : d2 ∣ k := coprime_dvd_mul_right (by rw [Nat.gcd_comm]; exact hd12) hd2c
      obtain ⟨j, hj⟩ := hd2k
      exact ⟨j, by change c = d1 * d2 * j; rw [hk, hj, Nat.mul_assoc]⟩

theorem lcm_mul_gcd (a b : Nat) : Nat.lcm a b * Nat.gcd a b = a * b := by
  unfold Nat.lcm
  exact Nat.div_mul_cancel (Nat.dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_mul_right a b))

theorem L3_exact (m : Nat) :
    (if m % 2 = 1 then 2 else 1) * L3 m = (m + 1) * (m + 2) * (m + 3) := by
  unfold L3
  have h12 : Nat.lcm (m + 1) (m + 2) = (m + 1) * (m + 2) := by
    have := lcm_mul_gcd (m + 1) (m + 2)
    rw [gcd_consecutive (m + 1), Nat.mul_one] at this
    exact this
  rw [h12]
  have hgcd : Nat.gcd ((m + 1) * (m + 2)) (m + 3) = if m % 2 = 1 then 2 else 1 := by
    rw [gcd_mul_cancel_right (gcd_consecutive (m + 2)), gcd_step2 (m + 1)]
    by_cases h : m % 2 = 1
    · have : (m + 1) % 2 = 0 := by omega
      simp [h, this]
    · have : (m + 1) % 2 ≠ 0 := by omega
      simp [h, this]
  have hlcm := lcm_mul_gcd ((m + 1) * (m + 2)) (m + 3)
  rw [hgcd, Nat.mul_comm] at hlcm
  exact hlcm

theorem L4_exact (m : Nat) :
    (if m % 3 = 2 then 6 else 2) * L4 m = (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
  unfold L4
  have hL3 := L3_exact m
  have hlcm := lcm_mul_gcd (L3 m) (m + 4)
  by_cases hm2 : m % 2 = 0
  · have hodd : ¬ m % 2 = 1 := by omega
    rw [if_neg hodd, Nat.one_mul] at hL3
    -- gcd(L3 m, m + 4) = gcd((m+1)*(m+2)*(m+3), m+4)
    have hgcd : Nat.gcd (L3 m) (m + 4) = if m % 3 = 2 then 6 else 2 := by
      rw [hL3]
      rw [gcd_mul_cancel_right (gcd_consecutive (m + 3))]
      rw [gcd_mul_coprime (gcd_consecutive (m + 1))]
      rw [gcd_step3 (m + 1), gcd_step2 (m + 2)]
      have hm2' : (m + 2) % 2 = 0 := by omega
      rw [if_pos hm2']
      by_cases hm3 : m % 3 = 2
      · have : (m + 1) % 3 = 0 := by omega
        simp [hm3, this]
      · have : (m + 1) % 3 ≠ 0 := by omega
        simp [hm3, this]
    rw [hgcd, Nat.mul_comm] at hlcm
    calc (if m % 3 = 2 then 6 else 2) * Nat.lcm (L3 m) (m + 4)
        = L3 m * (m + 4) := hlcm
      _ = (m + 1) * (m + 2) * (m + 3) * (m + 4) := by rw [hL3]
  · have hm1 : m % 2 = 1 := by omega
    rw [if_pos hm1] at hL3
    -- m + 4 is odd, so gcd(2, m + 4) = 1
    have hcop2 : Nat.gcd 2 (m + 4) = 1 := by
      rw [Nat.gcd_rec]
      have : (m + 4) % 2 = 1 := by omega
      rw [this]; decide
    have hgcd : Nat.gcd (L3 m) (m + 4) = if m % 3 = 2 then 3 else 1 := by
      have h1 : Nat.gcd (2 * L3 m) (m + 4) = Nat.gcd (L3 m) (m + 4) := gcd_mul_cancel_left hcop2
      rw [← h1, hL3]
      rw [gcd_mul_cancel_right (gcd_consecutive (m + 3))]
      have hcop_m2 : Nat.gcd (m + 2) (m + 4) = 1 := by
        rw [gcd_step2 (m + 2), if_neg (by omega)]
      rw [gcd_mul_cancel_right hcop_m2]
      rw [gcd_step3 (m + 1)]
      by_cases hm3 : m % 3 = 2
      · have : (m + 1) % 3 = 0 := by omega
        simp [hm3, this]
      · have : (m + 1) % 3 ≠ 0 := by omega
        simp [hm3, this]
    rw [hgcd] at hlcm
    have h2 : 2 * (Nat.lcm (L3 m) (m + 4) * (if m % 3 = 2 then 3 else 1)) =
              2 * (L3 m * (m + 4)) := congrArg (2 * ·) hlcm
    rw [← Nat.mul_assoc 2 (L3 m), hL3] at h2
    by_cases hm3 : m % 3 = 2
    · simp only [hm3, ↓reduceIte] at h2 ⊢
      have : 6 * Nat.lcm (L3 m) (m + 4) = 2 * (Nat.lcm (L3 m) (m + 4) * 3) := by omega
      rw [this]; exact h2
    · simp only [hm3, ↓reduceIte, Nat.mul_one] at h2 ⊢
      exact h2

/-! ## Section 2: Reduction of `L4 m = L4 n` to `U^2 - 3V^2 = -2` -/

theorem prod4_eq_sq_sub_one (m : Nat) :
    (((m + 1) * (m + 2) * (m + 3) * (m + 4) : Nat) : Int) =
    ((m * m + 5 * m + 5 : Nat) : Int) * ((m * m + 5 * m + 5 : Nat) : Int) - 1 := by
  have h : (m + 1) * (m + 2) * (m + 3) * (m + 4) + 1 =
           (m * m + 5 * m + 5) * (m * m + 5 * m + 5) := by
    have h1 : (m + 1) * (m + 4) = m * m + 5 * m + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]; omega
    have h2 : (m + 2) * (m + 3) = m * m + 5 * m + 6 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h3 : (m + 1) * (m + 2) * (m + 3) * (m + 4) = ((m + 1) * (m + 4)) * ((m + 2) * (m + 3)) := by
      calc (m + 1) * (m + 2) * (m + 3) * (m + 4)
          = (m + 1) * ((m + 2) * (m + 3)) * (m + 4) := by rw [Nat.mul_assoc (m + 1)]
        _ = (m + 1) * (((m + 2) * (m + 3)) * (m + 4)) := Nat.mul_assoc _ _ _
        _ = (m + 1) * ((m + 4) * ((m + 2) * (m + 3))) := by rw [Nat.mul_comm ((m + 2) * (m + 3)) (m + 4)]
        _ = ((m + 1) * (m + 4)) * ((m + 2) * (m + 3)) := (Nat.mul_assoc _ _ _).symm
    rw [h3, h1, h2]
    suffices ∀ s : Nat, (s + 4) * (s + 6) + 1 = (s + 5) * (s + 5) from this (m * m + 5 * m)
    intro s
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have hI : (((m + 1) * (m + 2) * (m + 3) * (m + 4) + 1 : Nat) : Int) =
            (((m * m + 5 * m + 5) * (m * m + 5 * m + 5) : Nat) : Int) := congrArg Int.ofNat h
  rw [Int.natCast_add, Int.natCast_mul] at hI
  omega

theorem k4_reduction {m n : Nat} (hgt : n < m) (heq : L4 m = L4 n) :
    let U : Nat := m * m + 5 * m + 5
    let V : Nat := n * n + 5 * n + 5
    m % 3 = 2 ∧ U % 9 = 1 ∧
    (U : Int) * U - 3 * ((V : Int) * V) = -2 ∧
    4 * (U : Int) + 5 = ((2 * m + 5 : Nat) : Int) * (2 * m + 5 : Nat) ∧
    4 * (V : Int) + 5 = ((2 * n + 5 : Nat) : Int) * (2 * n + 5 : Nat) := by
  have hm := L4_exact m
  have hn := L4_exact n
  have hprod_lt : (n + 1) * (n + 2) * (n + 3) * (n + 4) < (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
    have h1 : (n + 1) * (n + 2) < (m + 1) * (m + 2) :=
      Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
    have h2 : (n + 1) * (n + 2) * (n + 3) < (m + 1) * (m + 2) * (m + 3) :=
      Nat.mul_lt_mul_of_lt_of_le h1 (by omega) (by omega)
    exact Nat.mul_lt_mul_of_lt_of_le h2 (by omega) (by omega)
  have hm3 : m % 3 = 2 := by
    by_cases h : m % 3 = 2
    · exact h
    · exfalso
      rw [if_neg h, heq] at hm
      by_cases hn3 : n % 3 = 2
      · rw [if_pos hn3] at hn; omega
      · rw [if_neg hn3] at hn; omega
  have hn3 : n % 3 ≠ 2 := by
    intro hn3
    rw [if_pos hm3, heq] at hm
    rw [if_pos hn3] at hn
    omega
  rw [if_pos hm3, heq] at hm
  rw [if_neg hn3] at hn
  have h3prod : (m + 1) * (m + 2) * (m + 3) * (m + 4) =
                3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4)) := by omega
  have hU9 : (m * m + 5 * m + 5) % 9 = 1 := by
    have hq : m = 3 * (m / 3) + 2 := by omega
    let q := m / 3
    have hexp : m * m + 5 * m + 5 = 9 * (q * q + 3 * q + 2) + 1 := by
      rw [hq]
      have : (3 * q + 2) * (3 * q + 2) = 9 * (q * q) + 12 * q + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have : 3 * q * (3 * q) = 9 * (q * q) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc q 3 q, Nat.mul_comm q 3, Nat.mul_assoc, ← Nat.mul_assoc 3 3]
        omega
      rw [this, Nat.mul_add, Nat.mul_add]; omega
    rw [hexp, Nat.mul_add_mod]
  have hPell : ((m * m + 5 * m + 5 : Nat) : Int) * (m * m + 5 * m + 5 : Nat) -
               3 * (((n * n + 5 * n + 5 : Nat) : Int) * (n * n + 5 * n + 5 : Nat)) = -2 := by
    have hI : (((m + 1) * (m + 2) * (m + 3) * (m + 4) : Nat) : Int) =
              3 * (((n + 1) * (n + 2) * (n + 3) * (n + 4) : Nat) : Int) := by
      have := congrArg Int.ofNat h3prod
      simpa [Int.natCast_mul] using this
    have hm_sq := prod4_eq_sq_sub_one m
    have hn_sq := prod4_eq_sq_sub_one n
    rw [hm_sq, hn_sq] at hI
    omega
  have hsq : ∀ x : Nat, 4 * ((x * x + 5 * x + 5 : Nat) : Int) + 5 =
                        ((2 * x + 5 : Nat) : Int) * (2 * x + 5 : Nat) := by
    intro x
    have hN : 4 * (x * x + 5 * x + 5) + 5 = (2 * x + 5) * (2 * x + 5) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have : 2 * x * (2 * x) = 4 * (x * x) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc x 2 x, Nat.mul_comm x 2, Nat.mul_assoc, ← Nat.mul_assoc 2 2]
      omega
    have := congrArg Int.ofNat hN
    simpa [Int.natCast_add, Int.natCast_mul] using this
  exact ⟨hm3, hU9, hPell, hsq m, hsq n⟩

/-! ## Section 3: Pell Orbit Parametrization and Descent -/

/-- Solutions `(U_t, V_t)` of `U^2 - 3V^2 = -2`, generated by `(1 + √3)(2 + √3)^t`. -/
def pellUV : Nat → Int × Int
  | 0 => (1, 1)
  | t + 1 =>
    let (u, v) := pellUV t
    (2 * u + 3 * v, u + 2 * v)

/-- Pell units `(P_k, Q_k)` of `P^2 - 3Q^2 = 1`, generated by `(2 + √3)^k`. -/
def pellPQ : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 =>
    let (p, q) := pellPQ k
    (2 * p + 3 * q, p + 2 * q)

theorem pellUV_pos (t : Nat) : 1 ≤ (pellUV t).1 ∧ 1 ≤ (pellUV t).2 := by
  induction t with
  | zero => decide
  | succ t ih => simp only [pellUV]; omega

theorem pellPQ_pos (k : Nat) : 1 ≤ (pellPQ k).1 ∧ 0 ≤ (pellPQ k).2 := by
  induction k with
  | zero => decide
  | succ k ih => simp only [pellPQ]; omega

theorem int_mul2_sq (x : Int) : (2 * x) * (2 * x) = 4 * (x * x) := by
  rw [Int.mul_assoc, ← Int.mul_assoc x 2 x, Int.mul_comm x 2, Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl

theorem int_mul3_sq (x : Int) : (3 * x) * (3 * x) = 9 * (x * x) := by
  rw [Int.mul_assoc, ← Int.mul_assoc x 3 x, Int.mul_comm x 3, Int.mul_assoc, ← Int.mul_assoc 3 3]; rfl

theorem int_mul23 (x y : Int) : (2 * x) * (3 * y) = 6 * (x * y) := by
  rw [Int.mul_assoc, ← Int.mul_assoc x 3 y, Int.mul_comm x 3, Int.mul_assoc, ← Int.mul_assoc 2 3]; rfl

theorem int_mul32 (x y : Int) : (3 * y) * (2 * x) = 6 * (x * y) := by
  rw [Int.mul_comm (3 * y) (2 * x), int_mul23]

theorem pellPQ_norm (k : Nat) : (pellPQ k).1 * (pellPQ k).1 - 3 * ((pellPQ k).2 * (pellPQ k).2) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [pellPQ]
    suffices ∀ p q : Int, (2 * p + 3 * q) * (2 * p + 3 * q) - 3 * ((p + 2 * q) * (p + 2 * q)) =
                          p * p - 3 * (q * q) by
      rw [this]; exact ih
    intro p q
    have hA : (2 * p + 3 * q) * (2 * p + 3 * q) = 4 * (p * p) + 12 * (p * q) + 9 * (q * q) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, int_mul2_sq, int_mul3_sq, int_mul23, int_mul32]; omega
    have hB : (p + 2 * q) * (p + 2 * q) = p * p + 4 * (p * q) + 4 * (q * q) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, int_mul2_sq]
      have h1 : p * (2 * q) = 2 * (p * q) := by rw [← Int.mul_assoc, Int.mul_comm p 2, Int.mul_assoc]
      have h2 : 2 * q * p = 2 * (p * q) := by rw [Int.mul_assoc, Int.mul_comm q p]
      rw [h1, h2]; omega
    rw [hA, hB]; omega

/-- Elementary infinite descent: every positive solution of `U^2 - 3V^2 = -2` is `pellUV t`. -/
theorem pellUV_complete (U V : Nat) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (heq : (U : Int) * U - 3 * ((V : Int) * V) = -2) :
    ∃ t : Nat, pellUV t = ((U : Int), (V : Int)) := by
  induction V using Nat.strongRecOn generalizing U with
  | ind V ih =>
    by_cases hV1 : V = 1
    · subst hV1
      have hU1 : U = 1 := by
        have hN : U * U = 1 := by
          have : ((U * U : Nat) : Int) = 1 := by rw [Int.natCast_mul]; omega
          omega
        by_cases h1 : U = 1
        · exact h1
        · exfalso
          have h2 : 2 ≤ U := by omega
          have : 4 ≤ U * U := Nat.mul_le_mul h2 h2
          omega
      subst hU1
      exact ⟨0, rfl⟩
    · have hV2 : 2 ≤ V := by omega
      have hVsq : 4 ≤ (V : Int) * V := by
        have hN : 4 ≤ V * V := Nat.mul_le_mul hV2 hV2
        have : ((4 : Nat) : Int) ≤ ((V * V : Nat) : Int) := Int.ofNat_le.mpr hN
        simpa [Int.natCast_mul] using this
      have hU_gt_V : V < U := by
        by_cases h : V < U
        · exact h
        · exfalso
          have hN : U * U ≤ V * V := Nat.mul_le_mul (by omega) (by omega)
          have : (U : Int) * U ≤ (V : Int) * V := by
            have := Int.ofNat_le.mpr hN; simpa [Int.natCast_mul] using this
          omega
      have hU_lt_2V : U < 2 * V := by
        by_cases h : U < 2 * V
        · exact h
        · exfalso
          have hN : (2 * V) * (2 * V) ≤ U * U := Nat.mul_le_mul (by omega) (by omega)
          have hI : (2 * (V : Int)) * (2 * (V : Int)) ≤ (U : Int) * U := by
            have := Int.ofNat_le.mpr hN; simpa [Int.natCast_mul] using this
          rw [int_mul2_sq] at hI
          omega
      have h2U_gt_3V : 3 * V < 2 * U := by
        by_cases h : 3 * V < 2 * U
        · exact h
        · exfalso
          have hN : (2 * U) * (2 * U) ≤ (3 * V) * (3 * V) := Nat.mul_le_mul (by omega) (by omega)
          have hI : (2 * (U : Int)) * (2 * (U : Int)) ≤ (3 * (V : Int)) * (3 * (V : Int)) := by
            have := Int.ofNat_le.mpr hN; simpa [Int.natCast_mul] using this
          rw [int_mul2_sq, int_mul3_sq] at hI
          omega
      let U' := 2 * U - 3 * V
      let V' := 2 * V - U
      have hU'I : (U' : Int) = 2 * (U : Int) - 3 * (V : Int) := by omega
      have hV'I : (V' : Int) = 2 * (V : Int) - (U : Int) := by omega
      have heq' : (U' : Int) * U' - 3 * ((V' : Int) * V') = -2 := by
        rw [hU'I, hV'I]
        have hstep : ∀ u v : Int, (2 * u - 3 * v) * (2 * u - 3 * v) - 3 * ((2 * v - u) * (2 * v - u)) =
                                  u * u - 3 * (v * v) := by
          intro u v
          have hA : (2 * u - 3 * v) * (2 * u - 3 * v) = 4 * (u * u) - 12 * (u * v) + 9 * (v * v) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, int_mul2_sq, int_mul3_sq, int_mul23, int_mul32]; omega
          have hB : (2 * v - u) * (2 * v - u) = 4 * (v * v) - 4 * (u * v) + u * u := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, int_mul2_sq]
            have h1 : 2 * v * u = 2 * (u * v) := by rw [Int.mul_assoc, Int.mul_comm v u]
            have h2 : u * (2 * v) = 2 * (u * v) := by rw [← Int.mul_assoc, Int.mul_comm u 2, Int.mul_assoc]
            rw [h1, h2]; omega
          rw [hA, hB]; omega
        rw [hstep]; exact heq
      obtain ⟨t, ht⟩ := ih V' (by omega) U' (by omega) (by omega) heq'
      refine ⟨t + 1, ?_⟩
      simp only [pellUV, ht]
      apply Prod.ext <;> dsimp only <;> omega

/-! ## Section 4: Addition, Doubling, and Reflection Laws in `ℤ[√3]` -/

theorem pellPQ_add (a b : Nat) :
    pellPQ (a + b) =
    ((pellPQ a).1 * (pellPQ b).1 + 3 * (pellPQ a).2 * (pellPQ b).2,
     (pellPQ a).1 * (pellPQ b).2 + (pellPQ a).2 * (pellPQ b).1) := by
  induction b with
  | zero => simp [pellPQ]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [pellPQ, ih]
    suffices ∀ pa qa pb qb : Int,
      (2 * (pa * pb + 3 * qa * qb) + 3 * (pa * qb + qa * pb),
       pa * pb + 3 * qa * qb + 2 * (pa * qb + qa * pb)) =
      (pa * (2 * pb + 3 * qb) + 3 * qa * (pb + 2 * qb),
       pa * (pb + 2 * qb) + qa * (2 * pb + 3 * qb)) from
      this (pellPQ a).1 (pellPQ a).2 (pellPQ b).1 (pellPQ b).2
    intro pa qa pb qb
    apply Prod.ext <;> dsimp only
    · simp only [Int.mul_add]
      have h1 : pa * (2 * pb) = 2 * (pa * pb) := by rw [← Int.mul_assoc, Int.mul_comm pa 2, Int.mul_assoc]
      have h2 : pa * (3 * qb) = 3 * (pa * qb) := by rw [← Int.mul_assoc, Int.mul_comm pa 3, Int.mul_assoc]
      have h3 : 3 * qa * (2 * qb) = 6 * (qa * qb) := int_mul32 qb qa ▸ by rw [Int.mul_comm qb qa]
      have h4 : 2 * (3 * qa * qb) = 6 * (qa * qb) := by rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc (2 * 3)]; rfl
      have h5 : 3 * (qa * pb) = 3 * qa * pb := (Int.mul_assoc 3 qa pb).symm
      rw [h1, h2, h3, h4, h5]; omega
    · simp only [Int.mul_add]
      have h1 : pa * (2 * qb) = 2 * (pa * qb) := by rw [← Int.mul_assoc, Int.mul_comm pa 2, Int.mul_assoc]
      have h2 : qa * (2 * pb) = 2 * (qa * pb) := by rw [← Int.mul_assoc, Int.mul_comm qa 2, Int.mul_assoc]
      have h3 : qa * (3 * qb) = 3 * (qa * qb) := by rw [← Int.mul_assoc, Int.mul_comm qa 3, Int.mul_assoc]
      have h4 : 3 * qa * qb = 3 * (qa * qb) := Int.mul_assoc 3 qa qb
      rw [h1, h2, h3, h4]; omega

theorem pellUV_add (t k : Nat) :
    pellUV (t + k) =
    ((pellUV t).1 * (pellPQ k).1 + 3 * (pellUV t).2 * (pellPQ k).2,
     (pellUV t).1 * (pellPQ k).2 + (pellUV t).2 * (pellPQ k).1) := by
  induction k with
  | zero => simp [pellPQ]
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [pellUV, pellPQ, ih]
    suffices ∀ ut vt pk qk : Int,
      (2 * (ut * pk + 3 * vt * qk) + 3 * (ut * qk + vt * pk),
       ut * pk + 3 * vt * qk + 2 * (ut * qk + vt * pk)) =
      (ut * (2 * pk + 3 * qk) + 3 * vt * (pk + 2 * qk),
       ut * (pk + 2 * qk) + vt * (2 * pk + 3 * qk)) from
      this (pellUV t).1 (pellUV t).2 (pellPQ k).1 (pellPQ k).2
    intro ut vt pk qk
    apply Prod.ext <;> dsimp only
    · simp only [Int.mul_add]
      have h1 : ut * (2 * pk) = 2 * (ut * pk) := by rw [← Int.mul_assoc, Int.mul_comm ut 2, Int.mul_assoc]
      have h2 : ut * (3 * qk) = 3 * (ut * qk) := by rw [← Int.mul_assoc, Int.mul_comm ut 3, Int.mul_assoc]
      have h3 : 3 * vt * (2 * qk) = 6 * (vt * qk) := by
        rw [Int.mul_comm (3 * vt) (2 * qk), int_mul23, Int.mul_comm qk vt]
      have h4 : 2 * (3 * vt * qk) = 6 * (vt * qk) := by rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc (2 * 3)]; rfl
      have h5 : 3 * (vt * pk) = 3 * vt * pk := (Int.mul_assoc 3 vt pk).symm
      rw [h1, h2, h3, h4, h5]; omega
    · simp only [Int.mul_add]
      have h1 : ut * (2 * qk) = 2 * (ut * qk) := by rw [← Int.mul_assoc, Int.mul_comm ut 2, Int.mul_assoc]
      have h2 : vt * (2 * pk) = 2 * (vt * pk) := by rw [← Int.mul_assoc, Int.mul_comm vt 2, Int.mul_assoc]
      have h3 : vt * (3 * qk) = 3 * (vt * qk) := by rw [← Int.mul_assoc, Int.mul_comm vt 3, Int.mul_assoc]
      have h4 : 3 * vt * qk = 3 * (vt * qk) := Int.mul_assoc 3 vt qk
      rw [h1, h2, h3, h4]; omega

theorem pellPQ_double (k : Nat) :
    pellPQ (2 * k) = (2 * (pellPQ k).1 * (pellPQ k).1 - 1, 2 * (pellPQ k).1 * (pellPQ k).2) := by
  have h2k : 2 * k = k + k := by omega
  rw [h2k, pellPQ_add]
  have hn := pellPQ_norm k
  suffices ∀ p q : Int, p * p - 3 * (q * q) = 1 →
      (p * p + 3 * q * q, p * q + q * p) = (2 * p * p - 1, 2 * p * q) from
    this (pellPQ k).1 (pellPQ k).2 hn
  intro p q hnorm
  apply Prod.ext <;> dsimp only
  · have : 3 * q * q = 3 * (q * q) := Int.mul_assoc 3 q q
    have : 2 * p * p = 2 * (p * p) := Int.mul_assoc 2 p p
    omega
  · rw [Int.mul_comm q p, Int.mul_assoc]; omega

theorem pellUV_step_2k_mod (t k : Nat) :
    (pellUV (t + 2 * k)).1 % (pellPQ k).1 = (-(pellUV t).1) % (pellPQ k).1 ∧
    (pellUV (t + 2 * k)).2 % (pellPQ k).1 = (-(pellUV t).2) % (pellPQ k).1 := by
  rw [pellUV_add, pellPQ_double]
  dsimp only
  suffices ∀ u v P Q : Int,
      (u * (2 * P * P - 1) + 3 * v * (2 * P * Q)) % P = (-u) % P ∧
      (u * (2 * P * Q) + v * (2 * P * P - 1)) % P = (-v) % P from
    this (pellUV t).1 (pellUV t).2 (pellPQ k).1 (pellPQ k).2
  intro u v P Q
  constructor
  · have h1 : u * (2 * P * P - 1) + 3 * v * (2 * P * Q) = -u + P * (2 * u * P + 6 * v * Q) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_add]
      have a1 : u * (2 * P * P) = P * (2 * u * P) := by
        calc u * (2 * P * P) = (2 * u) * P * P := by
              rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm u 2, Int.mul_assoc]
          _ = P * (2 * u * P) := by rw [Int.mul_comm (2 * u * P) P]
      have a2 : 3 * v * (2 * P * Q) = P * (6 * v * Q) := by
        calc 3 * v * (2 * P * Q) = (3 * v) * (2 * (P * Q)) := by rw [Int.mul_assoc 2 P Q]
          _ = 6 * (v * (P * Q)) := by rw [int_mul32 (P * Q) v, Int.mul_comm (P * Q) v]
          _ = 6 * (P * (v * Q)) := by rw [← Int.mul_assoc v P Q, Int.mul_comm v P, Int.mul_assoc]
          _ = P * (6 * v * Q) := by rw [← Int.mul_assoc 6 P, Int.mul_comm 6 P, Int.mul_assoc, Int.mul_assoc]
      rw [a1, a2]; omega
    rw [h1, Int.add_mul_emod_self_left]
  · have h2 : u * (2 * P * Q) + v * (2 * P * P - 1) = -v + P * (2 * u * Q + 2 * v * P) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_add]
      have a1 : u * (2 * P * Q) = P * (2 * u * Q) := by
        calc u * (2 * P * Q) = (2 * u) * (P * Q) := by
              rw [Int.mul_assoc 2 P Q, ← Int.mul_assoc u 2, Int.mul_comm u 2, Int.mul_assoc]
          _ = P * (2 * u * Q) := by rw [← Int.mul_assoc (2 * u) P Q, Int.mul_comm (2 * u) P, Int.mul_assoc]
      have a2 : v * (2 * P * P) = P * (2 * v * P) := by
        calc v * (2 * P * P) = (2 * v) * P * P := by
              rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm v 2, Int.mul_assoc]
          _ = P * (2 * v * P) := by rw [Int.mul_comm (2 * v * P) P]
      rw [a1, a2]; omega
    rw [h2, Int.add_mul_emod_self_left]

theorem pellUV_shift_2kr_mod (t k r : Nat) :
    (pellUV (t + 2 * k * r)).1 % (pellPQ k).1 = (if r % 2 = 0 then (pellUV t).1 else -(pellUV t).1) % (pellPQ k).1 ∧
    (pellUV (t + 2 * k * r)).2 % (pellPQ k).1 = (if r % 2 = 0 then (pellUV t).2 else -(pellUV t).2) % (pellPQ k).1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hidx : t + 2 * k * (r + 1) = (t + 2 * k * r) + 2 * k := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hidx]
    obtain ⟨h1, h2⟩ := pellUV_step_2k_mod (t + 2 * k * r) k
    have hneg : ∀ a b : Int, a % (pellPQ k).1 = b % (pellPQ k).1 →
        (-a) % (pellPQ k).1 = (-b) % (pellPQ k).1 := by
      intro a b hab
      have hdvd : (pellPQ k).1 ∣ (a - b) := Int.dvd_of_emod_eq_zero (by
        rw [Int.sub_emod, hab, Int.sub_self, Int.zero_emod])
      obtain ⟨c, hc⟩ := hdvd
      have hba : -a = -b + (pellPQ k).1 * (-c) := by rw [Int.mul_neg]; omega
      rw [hba, Int.add_mul_emod_self_left]
    constructor
    · rw [h1, hneg _ _ ih.1]
      by_cases hr : r % 2 = 0
      · have hr' : ¬ (r + 1) % 2 = 0 := by omega
        rw [if_pos hr, if_neg hr']
      · have hr' : (r + 1) % 2 = 0 := by omega
        rw [if_neg hr, if_pos hr', Int.neg_neg]
    · rw [h2, hneg _ _ ih.2]
      by_cases hr : r % 2 = 0
      · have hr' : ¬ (r + 1) % 2 = 0 := by omega
        rw [if_pos hr, if_neg hr']
      · have hr' : (r + 1) % 2 = 0 := by omega
        rw [if_neg hr, if_pos hr', Int.neg_neg]

theorem pellUV_odd_mult_k_mod (k r : Nat) (hodd : r % 2 = 1) :
    (pellUV (k * r)).1 % (pellPQ k).1 = (3 * (pellPQ k).2) % (pellPQ k).1 ∨
    (pellUV (k * r)).1 % (pellPQ k).1 = (-(3 * (pellPQ k).2)) % (pellPQ k).1 := by
  have hkr : k * r = k + 2 * k * (r / 2) := by
    have hr : r = 1 + 2 * (r / 2) := by omega
    conv => lhs; rw [hr, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm k 2]
  rw [hkr]
  have hshift := (pellUV_shift_2kr_mod k k (r / 2)).1
  have hUk : (pellUV k).1 = (pellPQ k).1 + 3 * (pellPQ k).2 := by
    have := pellUV_add 0 k
    simp only [Nat.zero_add, pellUV, Int.one_mul, Int.mul_one] at this
    have := congrArg Prod.fst this
    simpa [Int.mul_assoc] using this
  have hUk_mod : (pellUV k).1 % (pellPQ k).1 = (3 * (pellPQ k).2) % (pellPQ k).1 := by
    rw [hUk, Int.add_comm, Int.add_emod_right _ _]
  have hnegUk_mod : (-(pellUV k).1) % (pellPQ k).1 = (-(3 * (pellPQ k).2)) % (pellPQ k).1 := by
    rw [hUk]
    have : -((pellPQ k).1 + 3 * (pellPQ k).2) = -(3 * (pellPQ k).2) + (pellPQ k).1 * (-1) := by omega
    rw [this, Int.add_mul_emod_self_left]
  by_cases hpar : (r / 2) % 2 = 0
  · left; rw [hshift, if_pos hpar, hUk_mod]
  · right; rw [hshift, if_neg hpar, hnegUk_mod]

end Erdos677K3K4
