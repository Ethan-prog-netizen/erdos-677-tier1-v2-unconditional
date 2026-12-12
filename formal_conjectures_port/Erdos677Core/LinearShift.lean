import Erdos677Core.Basic
import Erdos677Core.Bertrand
import Erdos677Core.SylvesterSchur

namespace Erdos677Core

/-!
# Part 2: General Prime-Cap, Binomial Prime-Escape, and Linear-Shift Closures (`D ∈ [k, C * k]`)

This module proves, in 100% unconditional `Init`-only Lean 4.14.0:
1. **Exact Prime-Cap Theorem** (`prime_cap`, `prime_cap_right`):
   If `m ≥ n + k` and `L k m = L k n`, then every prime `p ∣ L k m` satisfies `p ≤ (m - n) + k - 1`.
2. **Sharpest Master Binomial Prime-Escape** (`erdos_677_of_choose_gt_prime_pow_prod`):
   If `maxPrimePowProd ((m - n) + k - 1) (m + k) < choose (m + k) k`, then `L k m ≠ L k n`.
3. **Prime-Counting & Primorial Escape Theorems** (`erdos_677_of_pi_lt`, `erdos_677_of_primorial_escape`).
4. **Chebyshev Prime-Counting Upper Bound** (`chebyshev_pi_bound`):
   For all `r ≥ 1` and all `x`, `r * (pi x - pi (4 ^ r)) ≤ x`.
5. **Explicit Linear-Shift Closures**:
   - `erdos_677_linear_shift_general`: for ANY `C ≥ 1`, all `k ≥ 4 * pi (4 ^ (2 * (C + 1)))`,
     all `m ≥ n + k` with `m - n ≤ C * k` and `k ^ 4 < m + k`, `L k m ≠ L k n`.
   - `erdos_677_linear_shift_explicit`: closed-form version requiring `k ≥ 4 * 4 ^ (2 * (C + 1))`.
   - `erdos_677_linear_shift_C2` (`D ≤ 2k`, `k ≥ 432`, `k ^ 8 < m + k`),
     `erdos_677_linear_shift_C3` (`D ≤ 3k`, `k ≥ 1720`, `k ^ 10 < m + k`),
     `erdos_677_linear_shift_C4` (`D ≤ 4k`, `k ≥ 16416`, `k ^ 12 < m + k`).
6. **Additional Unconditional Closures**:
   - `erdos_677_k1` (`k = 1`, all `m > n`), `erdos_677_k2` (`k = 2`, all `m > n`),
   - `erdos_677_of_prime_in_block` (any prime in `(m, m + k]`),
   - `erdos_677_of_large_shift` (`k * (n + k) < m + k`).
-/

/-!
## 1. Exact Prime-Cap Theorem
-/

/-- **Exact Prime-Cap Theorem**:
    If `m ≥ n + k` and `L k m = L k n`, then every prime `p ∣ L k m` satisfies
    `p ≤ (m - n) + k - 1`. -/
theorem prime_cap {k m n p : Nat} (hmn : n + k ≤ m) (heq : L k m = L k n)
    (hp : IsPrime p) (hdvd : p ∣ L k m) : p ≤ (m - n) + k - 1 := by
  have hdvd_n : p ∣ L k n := by rwa [← heq]
  rcases (prime_dvd_L_iff hp).mp hdvd with ⟨i, hi1, hik, hpi⟩
  rcases (prime_dvd_L_iff hp).mp hdvd_n with ⟨j, hj1, hjk, hpj⟩
  have hlt : n + j < m + i := by omega
  have hdiff : p ∣ (m + i) - (n + j) := by
    rcases hpj with ⟨a, ha⟩
    rcases hpi with ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    rw [Nat.mul_sub_left_distrib, ← ha, ← hb]
  have hpos : 0 < (m + i) - (n + j) := by omega
  have hle : p ≤ (m + i) - (n + j) := Nat.le_of_dvd hpos hdiff
  omega

/-- Symmetric version of `prime_cap` for primes dividing `L k n`. -/
theorem prime_cap_right {k m n p : Nat} (hmn : n + k ≤ m) (heq : L k m = L k n)
    (hp : IsPrime p) (hdvd : p ∣ L k n) : p ≤ (m - n) + k - 1 :=
  prime_cap hmn heq hp (by rwa [heq])

/-!
## 2. Binomial Prime-Escape Theorems
-/

/-- **Master Binomial Prime-Escape Theorem**:
    If `maxPrimePowProd ((m - n) + k - 1) (m + k) < choose (m + k) k`, then `L k m ≠ L k n`. -/
theorem erdos_677_of_choose_gt_prime_pow_prod {k m n : Nat} (hk : 1 ≤ k) (hmn : n + k ≤ m)
    (hgt : maxPrimePowProd ((m - n) + k - 1) (m + k) < choose (m + k) k) :
    L k m ≠ L k n := by
  intro heq
  have hcap : ∀ p, IsPrime p → p ∣ choose (m + k) k → p ≤ (m - n) + k - 1 :=
    fun p hp hdvd => prime_cap hmn heq hp (prime_dvd_choose_imp_dvd_L hp hdvd)
  have hle := choose_le_maxPrimePowProd (m := m) (k := k) (P := (m - n) + k - 1) (by omega) hcap
  omega

/-- **Prime-Counting Escape Theorem**:
    If `pi ((m - n) + k - 1) < k` and `k ^ k < (m + k) ^ (k - pi ((m - n) + k - 1))`,
    then `L k m ≠ L k n`. -/
theorem erdos_677_of_pi_lt {k m n : Nat} (hk : 1 ≤ k) (hmn : n + k ≤ m)
    (hpi : pi ((m - n) + k - 1) < k)
    (hgt : k ^ k < (m + k) ^ (k - pi ((m - n) + k - 1))) :
    L k m ≠ L k n := by
  intro heq
  have hcap : ∀ p, IsPrime p → p ∣ choose (m + k) k → p ≤ (m - n) + k - 1 :=
    fun p hp hdvd => prime_cap hmn heq hp (prime_dvd_choose_imp_dvd_L hp hdvd)
  have h1 := pow_le_pow_mul_choose m k
  have h2 := choose_le_pow_pi (m := m) (k := k) (P := (m - n) + k - 1) (by omega) hcap
  have h12 : (m + k) ^ k ≤ k ^ k * (m + k) ^ pi ((m - n) + k - 1) :=
    Nat.le_trans h1 (Nat.mul_le_mul_left (k ^ k) h2)
  have hpos : 0 < (m + k) ^ pi ((m - n) + k - 1) := Nat.pow_pos (by omega)
  have hlt : k ^ k * (m + k) ^ pi ((m - n) + k - 1) <
      (m + k) ^ (k - pi ((m - n) + k - 1)) * (m + k) ^ pi ((m - n) + k - 1) :=
    Nat.mul_lt_mul_of_pos_right hgt hpos
  rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)] at hlt
  omega

/-- **Primorial Escape Theorem**:
    If `k ^ k * (m + k) ^ pi (isqrt (m + k)) * 4 ^ ((m - n) + k - 1) < (m + k) ^ k`,
    then `L k m ≠ L k n`. -/
theorem erdos_677_of_primorial_escape {k m n : Nat} (hk : 1 ≤ k) (hmn : n + k ≤ m)
    (hgt : k ^ k * (m + k) ^ pi (isqrt (m + k)) * 4 ^ ((m - n) + k - 1) < (m + k) ^ k) :
    L k m ≠ L k n := by
  intro heq
  have hcap : ∀ p, IsPrime p → p ∣ choose (m + k) k → p ≤ (m - n) + k - 1 :=
    fun p hp hdvd => prime_cap hmn heq hp (prime_dvd_choose_imp_dvd_L hp hdvd)
  have hvanish : ∀ p, IsPrime p → (m - n) + k - 1 < p → p ≤ (m - n) + k - 1 → m + k < p * p →
      vp p (choose (m + k) k) = 0 := by
    intro p _ h1 h2; omega
  have h1 := pow_le_pow_mul_choose m k
  have h2 := choose_le_sqrt_mul_primorial (N := m + k) (K := k)
    (P := (m - n) + k - 1) (Q := (m - n) + k - 1) (by omega) (by omega) hcap hvanish
  rw [Nat.min_self] at h2
  have h3 := primorial_le_four_pow ((m - n) + k - 1)
  have h23 : choose (m + k) k ≤ (m + k) ^ pi (isqrt (m + k)) * 4 ^ ((m - n) + k - 1) :=
    Nat.le_trans h2 (Nat.mul_le_mul_left _ h3)
  have h123 : (m + k) ^ k ≤ k ^ k * (m + k) ^ pi (isqrt (m + k)) * 4 ^ ((m - n) + k - 1) := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left (k ^ k) h23)
  exact Nat.not_lt_of_ge h123 hgt

/-!
## 3. Chebyshev Prime-Counting Upper Bound (`pi x ≤ x / r + pi (4 ^ r)`)
-/

/-- Every prime `p ∈ (A, x]` contributes a factor `p ≥ A` to `primorial x`,
    so `A ^ (pi x - pi A) ≤ primorial x`. -/
theorem pow_pi_sub_le_primorial (A x : Nat) : A ^ (pi x - pi A) ≤ primorial x := by
  induction x with
  | zero =>
    simp [pi, primorial]
  | succ y ih =>
    by_cases hle : y + 1 ≤ A
    · have hpi : pi (y + 1) ≤ pi A := pi_mono hle
      have hsub : pi (y + 1) - pi A = 0 := by omega
      rw [hsub, Nat.pow_zero]
      exact primorial_pos (y + 1)
    · have hAy : A ≤ y := by omega
      have hpiA : pi A ≤ pi y := pi_mono hAy
      simp only [pi, primorial]
      cases hp : isPrimeBool (y + 1) with
      | false =>
        simpa using ih
      | true =>
        simp only [ite_true]
        have hsub : pi y + 1 - pi A = (pi y - pi A) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm (y + 1)]
        exact Nat.mul_le_mul ih (by omega)

/-- Helper: `1 < a → a ^ u ≤ a ^ v → u ≤ v`. -/
private theorem le_of_pow_le_pow_right {a u v : Nat} (ha : 1 < a) (h : a ^ u ≤ a ^ v) : u ≤ v := by
  apply Classical.byContradiction
  intro hlt
  have hvu : v < u := Nat.lt_of_not_ge hlt
  have := pow_lt_pow_right ha hvu
  omega

/-- **Chebyshev Prime-Counting Upper Bound**:
    For every `r ≥ 1` and every `x : Nat`, `r * (pi x - pi (4 ^ r)) ≤ x`. -/
theorem chebyshev_pi_bound (r x : Nat) :
    r * (pi x - pi (4 ^ r)) ≤ x := by
  have h1 : (4 ^ r) ^ (pi x - pi (4 ^ r)) ≤ primorial x := pow_pi_sub_le_primorial (4 ^ r) x
  have h2 : primorial x ≤ 4 ^ x := primorial_le_four_pow x
  have h3 : 4 ^ (r * (pi x - pi (4 ^ r))) ≤ 4 ^ x := by
    rw [Nat.pow_mul]
    exact Nat.le_trans h1 h2
  exact le_of_pow_le_pow_right (by decide) h3

/-- Corollary: `pi x ≤ x / r + pi (4 ^ r)` for all `r ≥ 1` and `x : Nat`. -/
theorem pi_le_div_add_pi_four_pow {r : Nat} (hr : 1 ≤ r) (x : Nat) :
    pi x ≤ x / r + pi (4 ^ r) := by
  have h := chebyshev_pi_bound r x
  have hdiv : pi x - pi (4 ^ r) ≤ x / r :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h)
  omega

/-!
## 4. Linear-Shift Closure Theorems (`D ≤ C * k`, for General `C` and `C = 2, 3, 4`)
-/

/-- Helper: if `a * pi P ≤ (a - 1) * k` (with `a ≥ 1`) and `k ^ a < m + k`,
    then `k ^ k < (m + k) ^ (k - pi P)`. -/
private theorem pow_escape_of_ratio {k m P a : Nat} (hk : 1 ≤ k) (ha : 1 ≤ a)
    (hpi : a * pi P ≤ (a - 1) * k) (hm : k ^ a < m + k) :
    k ^ k < (m + k) ^ (k - pi P) := by
  have hsplit : (a - 1) * k + k = a * k := by
    rw [Nat.mul_sub_right_distrib, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k ha)]
  have hpi_lt : pi P < k := by
    have : a * pi P < a * k := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hka : k ≤ a * (k - pi P) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hsub_pos : 0 < k - pi P := by omega
  have h1 : k ^ k ≤ k ^ (a * (k - pi P)) := Nat.pow_le_pow_right hk hka
  have h2 : (k ^ a) ^ (k - pi P) < (m + k) ^ (k - pi P) := pow_lt_pow_left hm hsub_pos
  rw [← Nat.pow_mul] at h2
  exact Nat.lt_of_le_of_lt h1 h2

/-- **General Linear-Shift Closure Theorem (`D ≤ C * k`)**:
    For ANY `C ≥ 1`, any `k ≥ 4 * pi (4 ^ (2 * (C + 1)))`, and any `m ≥ n + k`
    with `m - n ≤ C * k` and `k ^ 4 < m + k`, we have `L k m ≠ L k n`. -/
theorem erdos_677_linear_shift_general {C k m n : Nat} (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hmn : n + k ≤ m) (hD : m - n ≤ C * k)
    (hk_lo : 4 * pi (4 ^ (2 * (C + 1))) ≤ k)
    (hm_lo : k ^ 4 < m + k) :
    L k m ≠ L k n := by
  have hr : 1 ≤ 2 * (C + 1) := by omega
  have hP : (m - n) + k - 1 ≤ (C + 1) * k := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hpi1 : pi ((m - n) + k - 1) ≤ ((m - n) + k - 1) / (2 * (C + 1)) + pi (4 ^ (2 * (C + 1))) :=
    pi_le_div_add_pi_four_pow hr _
  have hdiv : ((m - n) + k - 1) / (2 * (C + 1)) ≤ k / 2 := by
    have hmul_le : ((m - n) + k - 1) / (2 * (C + 1)) * (2 * (C + 1)) ≤ (C + 1) * k :=
      Nat.le_trans (Nat.div_mul_le_self _ _) hP
    have h2 : ((m - n) + k - 1) / (2 * (C + 1)) * 2 ≤ k := by
      have hre : ((m - n) + k - 1) / (2 * (C + 1)) * (2 * (C + 1)) =
          (((m - n) + k - 1) / (2 * (C + 1)) * 2) * (C + 1) := by
        rw [Nat.mul_assoc]
      rw [hre, Nat.mul_comm (C + 1) k] at hmul_le
      exact le_of_mul_le_mul_right hmul_le (by omega)
    exact (Nat.le_div_iff_mul_le (by decide)).mpr h2
  have h4pi : 4 * pi ((m - n) + k - 1) ≤ 3 * k := by omega
  have hpi_lt : pi ((m - n) + k - 1) < k := by omega
  exact erdos_677_of_pi_lt hk hmn hpi_lt
    (pow_escape_of_ratio (a := 4) hk (by decide) h4pi hm_lo)

/-- Purely closed-form corollary of `erdos_677_linear_shift_general` with no `pi` in the hypothesis:
    for ANY `C ≥ 1`, all `k ≥ 4 * 4 ^ (2 * (C + 1))`, and all `m ≥ n + k` with `m - n ≤ C * k`
    and `k ^ 4 < m + k`, `L k m ≠ L k n`. -/
theorem erdos_677_linear_shift_explicit {C k m n : Nat} (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hmn : n + k ≤ m) (hD : m - n ≤ C * k)
    (hk_lo : 4 * 4 ^ (2 * (C + 1)) ≤ k)
    (hm_lo : k ^ 4 < m + k) :
    L k m ≠ L k n := by
  have hpi_le : pi (4 ^ (2 * (C + 1))) ≤ 4 ^ (2 * (C + 1)) := pi_le_self _
  exact erdos_677_linear_shift_general hC hk hmn hD (by omega) hm_lo

/-- Kernel-verified exact values of `pi (4 ^ r)` for `r = 4, 5` via chunked linear-time accumulator. -/
private def piStep (cur piCur : Nat) : Nat → Nat
  | 0 => piCur
  | fuel + 1 =>
    let next := cur + 1
    let piNext := piCur + (if isPrimeBool next then 1 else 0)
    piStep next piNext fuel

private theorem piStep_eq (cur piCur fuel : Nat) (hpi : pi cur = piCur) :
    pi (cur + fuel) = piStep cur piCur fuel := by
  induction fuel generalizing cur piCur with
  | zero => simpa [piStep] using hpi
  | succ f ih =>
    simp only [piStep]
    have hnext : pi (cur + 1) = piCur + (if isPrimeBool (cur + 1) = true then 1 else 0) := by
      simp [pi, hpi]
    have hrec := ih (cur + 1) _ hnext
    rwa [show cur + 1 + f = cur + (f + 1) by omega] at hrec

private theorem pi_100 : pi 100 = 25 := by
  have h : piStep 0 0 100 = 25 := by decide
  rw [← h]; exact piStep_eq 0 0 100 rfl

private theorem pi_200 : pi 200 = 46 := by
  have h : piStep 100 25 100 = 46 := by decide
  rw [← h]; exact piStep_eq 100 25 100 pi_100

private theorem pi_256_eq : pi 256 = 54 := by
  have h : piStep 200 46 56 = 54 := by decide
  rw [← h]; exact piStep_eq 200 46 56 pi_200

private theorem pi_1024_eq : pi 1024 = 172 := by
  have h0 : piStep 200 46 50 = 53 := by decide
  have h1 : piStep 250 53 50 = 62 := by decide
  have h2 : piStep 300 62 50 = 70 := by decide
  have h3 : piStep 350 70 50 = 78 := by decide
  have h4 : piStep 400 78 50 = 87 := by decide
  have h5 : piStep 450 87 50 = 95 := by decide
  have h6 : piStep 500 95 50 = 101 := by decide
  have h7 : piStep 550 101 50 = 109 := by decide
  have h8 : piStep 600 109 50 = 118 := by decide
  have h9 : piStep 650 118 50 = 125 := by decide
  have h10 : piStep 700 125 50 = 132 := by decide
  have h11 : piStep 750 132 50 = 139 := by decide
  have h12 : piStep 800 139 50 = 146 := by decide
  have h13 : piStep 850 146 50 = 154 := by decide
  have h14 : piStep 900 154 50 = 161 := by decide
  have h15 : piStep 950 161 50 = 168 := by decide
  have h16 : piStep 1000 168 24 = 172 := by decide
  have p0 : pi 250 = 53 := by rw [← h0]; exact piStep_eq 200 46 50 pi_200
  have p1 : pi 300 = 62 := by rw [← h1]; exact piStep_eq 250 53 50 p0
  have p2 : pi 350 = 70 := by rw [← h2]; exact piStep_eq 300 62 50 p1
  have p3 : pi 400 = 78 := by rw [← h3]; exact piStep_eq 350 70 50 p2
  have p4 : pi 450 = 87 := by rw [← h4]; exact piStep_eq 400 78 50 p3
  have p5 : pi 500 = 95 := by rw [← h5]; exact piStep_eq 450 87 50 p4
  have p6 : pi 550 = 101 := by rw [← h6]; exact piStep_eq 500 95 50 p5
  have p7 : pi 600 = 109 := by rw [← h7]; exact piStep_eq 550 101 50 p6
  have p8 : pi 650 = 118 := by rw [← h8]; exact piStep_eq 600 109 50 p7
  have p9 : pi 700 = 125 := by rw [← h9]; exact piStep_eq 650 118 50 p8
  have p10 : pi 750 = 132 := by rw [← h10]; exact piStep_eq 700 125 50 p9
  have p11 : pi 800 = 139 := by rw [← h11]; exact piStep_eq 750 132 50 p10
  have p12 : pi 850 = 146 := by rw [← h12]; exact piStep_eq 800 139 50 p11
  have p13 : pi 900 = 154 := by rw [← h13]; exact piStep_eq 850 146 50 p12
  have p14 : pi 950 = 161 := by rw [← h14]; exact piStep_eq 900 154 50 p13
  have p15 : pi 1000 = 168 := by rw [← h15]; exact piStep_eq 950 161 50 p14
  rw [← h16]; exact piStep_eq 1000 168 24 p15

private theorem pi_4096_le : pi 4096 ≤ 1368 := by
  have := pi_le_div_three_add_two 4096
  omega

/-- **Linear-Shift Closure for `C = 2` (`D = m - n ≤ 2 * k`)**:
    For all `k ≥ 432` and all `m ≥ n + k` with `m - n ≤ 2 * k` and `k ^ 8 < m + k`,
    `L k m ≠ L k n`. -/
theorem erdos_677_linear_shift_C2 {k m n : Nat} (hk : 432 ≤ k) (hmn : n + k ≤ m)
    (hD : m - n ≤ 2 * k) (hm_lo : k ^ 8 < m + k) :
    L k m ≠ L k n := by
  have hpi1 : pi ((m - n) + k - 1) ≤ ((m - n) + k - 1) / 4 + pi (4 ^ 4) :=
    pi_le_div_add_pi_four_pow (r := 4) (by decide) _
  have h44 : pi (4 ^ 4) = 54 := pi_256_eq
  have h8pi : 8 * pi ((m - n) + k - 1) ≤ 7 * k := by omega
  exact erdos_677_of_pi_lt (by omega) hmn (by omega)
    (pow_escape_of_ratio (a := 8) (by omega) (by decide) h8pi hm_lo)

/-- **Linear-Shift Closure for `C = 3` (`D = m - n ≤ 3 * k`)**:
    For all `k ≥ 1720` and all `m ≥ n + k` with `m - n ≤ 3 * k` and `k ^ 10 < m + k`,
    `L k m ≠ L k n`. -/
theorem erdos_677_linear_shift_C3 {k m n : Nat} (hk : 1720 ≤ k) (hmn : n + k ≤ m)
    (hD : m - n ≤ 3 * k) (hm_lo : k ^ 10 < m + k) :
    L k m ≠ L k n := by
  have hpi1 : pi ((m - n) + k - 1) ≤ ((m - n) + k - 1) / 5 + pi (4 ^ 5) :=
    pi_le_div_add_pi_four_pow (r := 5) (by decide) _
  have h45 : pi (4 ^ 5) = 172 := pi_1024_eq
  have h10pi : 10 * pi ((m - n) + k - 1) ≤ 9 * k := by omega
  exact erdos_677_of_pi_lt (by omega) hmn (by omega)
    (pow_escape_of_ratio (a := 10) (by omega) (by decide) h10pi hm_lo)

/-- **Linear-Shift Closure for `C = 4` (`D = m - n ≤ 4 * k`)**:
    For all `k ≥ 16416` and all `m ≥ n + k` with `m - n ≤ 4 * k` and `k ^ 12 < m + k`,
    `L k m ≠ L k n`. -/
theorem erdos_677_linear_shift_C4 {k m n : Nat} (hk : 16416 ≤ k) (hmn : n + k ≤ m)
    (hD : m - n ≤ 4 * k) (hm_lo : k ^ 12 < m + k) :
    L k m ≠ L k n := by
  have hpi1 : pi ((m - n) + k - 1) ≤ ((m - n) + k - 1) / 6 + pi (4 ^ 6) :=
    pi_le_div_add_pi_four_pow (r := 6) (by decide) _
  have h46 : pi (4 ^ 6) ≤ 1368 := pi_4096_le
  have h12pi : 12 * pi ((m - n) + k - 1) ≤ 11 * k := by omega
  exact erdos_677_of_pi_lt (by omega) hmn (by omega)
    (pow_escape_of_ratio (a := 12) (by omega) (by decide) h12pi hm_lo)

/-!
## 5. Additional Unconditional Closures (`k = 1`, `k = 2`, Prime-in-Block, Large-Shift)
-/

/-- **Erdős #677 for `k = 1`**: for all `m > n`, `L 1 m ≠ L 1 n`. -/
theorem erdos_677_k1 {m n : Nat} (hmn : n + 1 ≤ m) : L 1 m ≠ L 1 n := by
  rw [L_one, L_one]; omega

/-- **Erdős #677 for `k = 2`**: for all `m > n`, `L 2 m ≠ L 2 n`. -/
theorem erdos_677_k2 {m n : Nat} (hmn : n + 1 ≤ m) : L 2 m ≠ L 2 n := by
  have hL2 : ∀ x, L 2 x = (x + 1) * (x + 2) := by
    intro x
    have hcop : Nat.gcd (x + 1) (x + 2) = 1 := by
      have hd : Nat.gcd (x + 1) (x + 2) ∣ (x + 2) - (x + 1) := by
        have h1 := Nat.gcd_dvd_left (x + 1) (x + 2)
        have h2 := Nat.gcd_dvd_right (x + 1) (x + 2)
        rcases h1 with ⟨a, ha⟩
        rcases h2 with ⟨b, hb⟩
        refine ⟨b - a, ?_⟩
        rw [Nat.mul_sub_left_distrib, ← ha, ← hb]
      rw [show (x + 2) - (x + 1) = 1 by omega] at hd
      exact Nat.eq_one_of_dvd_one hd
    have hlcm : L 2 x = Nat.lcm (x + 1) (x + 2) := by
      simp [L, Nat.lcm_comm]
    rw [hlcm, Nat.lcm, hcop, Nat.div_one]
  rw [hL2 m, hL2 n]
  have hlt : (n + 1) * (n + 2) < (m + 1) * (m + 2) :=
    Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  omega

/-- **Prime-in-Block Closure**:
    If `m ≥ n + k` and there exists a prime `p` with `m < p ≤ m + k`, then `L k m ≠ L k n`. -/
theorem erdos_677_of_prime_in_block {k m n p : Nat} (hmn : n + k ≤ m)
    (hp : IsPrime p) (h1 : m < p) (h2 : p ≤ m + k) : L k m ≠ L k n := by
  intro heq
  have hdvd_m : p ∣ L k m := by
    refine (prime_dvd_L_iff hp).mpr ⟨p - m, by omega, by omega, ?_⟩
    rw [Nat.add_sub_cancel' (by omega)]
    exact Nat.dvd_refl p
  have hdvd_n : p ∣ L k n := by rwa [← heq]
  rcases (prime_dvd_L_iff hp).mp hdvd_n with ⟨j, hj1, hjk, ⟨c, hc⟩⟩
  have hc0 : c ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at hc; omega
  have : p ≤ n + j := by
    calc p = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * c := Nat.mul_le_mul_left p (by omega)
      _ = n + j := hc.symm
  omega

/-- **Large-Shift Size Closure**:
    For all `k ≥ 1`, if `k * (n + k) < m + k`, then `L k m ≠ L k n` (in fact `L k n < L k m`). -/
theorem erdos_677_of_large_shift {k m n : Nat} (hk : 1 ≤ k) (hlarge : k * (n + k) < m + k) :
    L k m ≠ L k n := by
  have h1 : L k n ≤ (n + k) ^ k := L_le_pow k n
  have h2 : (m + k) ^ k ≤ k ^ k * choose (m + k) k := pow_le_pow_mul_choose m k
  have h3 : choose (m + k) k ≤ L k m := choose_le_L m k
  have h4 : k ^ k * L k n < k ^ k * L k m := by
    have ha : k ^ k * L k n ≤ (k * (n + k)) ^ k := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left (k ^ k) h1
    have hb : (k * (n + k)) ^ k < (m + k) ^ k := pow_lt_pow_left hlarge hk
    have hc : (m + k) ^ k ≤ k ^ k * L k m := Nat.le_trans h2 (Nat.mul_le_mul_left (k ^ k) h3)
    exact Nat.lt_of_le_of_lt ha (Nat.lt_of_lt_of_le hb hc)
  intro heq
  rw [heq] at h4
  exact Nat.lt_irrefl _ h4

end Erdos677Core
