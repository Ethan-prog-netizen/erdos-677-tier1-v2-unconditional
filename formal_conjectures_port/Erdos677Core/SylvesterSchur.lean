import Erdos677Core.Basic
import Erdos677Core.Bertrand
import Erdos677Core.Ladders

namespace Erdos677Core

/-!
# Sylvester–Schur Theorem and Adjacent-Block Closure of Erdős Problem #677

This module proves:
1. **Sylvester–Schur's Theorem** (`sylvester_schur`): for all `k ≥ 1` and `n ≥ k`,
   there exists a prime `p > k` dividing `L k n = lcm(n+1, ..., n+k)`.
2. **Adjacent-Block Prime Cap** (`adjacent_prime_cap`): if `L k (n + k) = L k n`,
   then every prime `p ∣ L (2 * k) n` satisfies `p ≤ 2 * k - 1`.
3. **Erdős Problem #677 for Adjacent Blocks** (`erdos_677_adjacent_all_k`):
   for all `k ≥ 1` and all `n : Nat`, `L k (n + k) ≠ L k n`.

All proofs are 100% elementary, self-contained, and `Init`-only.
-/

/-- Helper: `a < b → 0 < t → a ^ t < b ^ t`. -/
theorem pow_lt_pow_left {a b t : Nat} (h : a < b) (ht : 0 < t) : a ^ t < b ^ t := by
  cases t with
  | zero => omega
  | succ t' =>
    clear ht
    induction t' with
    | zero => simpa using h
    | succ s ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt h))
        (Nat.mul_lt_mul_of_pos_right ih (by omega))

/-- Helper: `1 < a → m < n → a ^ m < a ^ n`. -/
theorem pow_lt_pow_right {a m n : Nat} (ha : 1 < a) (h : m < n) : a ^ m < a ^ n := by
  have h1 : a ^ m * 1 < a ^ m * a ^ (n - m) := by
    have hpow : 1 < a ^ (n - m) := by
      have hge : 1 ≤ n - m := by omega
      have h2 : a ^ 1 ≤ a ^ (n - m) := Nat.pow_le_pow_right (by omega) hge
      rw [Nat.pow_one] at h2
      omega
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by omega))
  rw [Nat.mul_one, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)] at h1
  exact h1

/-- Helper: if `a ^ t ≤ b ^ t` and `0 < t`, then `a ≤ b`. -/
theorem le_of_pow_le_pow {a b t : Nat} (ht : 0 < t) (h : a ^ t ≤ b ^ t) : a ≤ b := by
  apply Classical.byContradiction
  intro hlt
  have hpow := pow_lt_pow_left (Nat.lt_of_not_ge hlt) ht
  omega

/-- Helper: `pi n ≤ n` for all `n`. -/
theorem pi_le_self (n : Nat) : pi n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [pi]
    split <;> omega

/-- Helper: `48 * q * q < 2 ^ q` for all `q ≥ 13`. -/
theorem mul48_sq_lt_two_pow {q : Nat} (hq : 13 ≤ q) : 48 * q * q < 2 ^ q := by
  induction q with
  | zero => omega
  | succ m ih =>
    by_cases hm : 13 ≤ m
    · have hih := ih hm
      have hsq : (m + 1) * (m + 1) ≤ 2 * (m * m) := by
        have h1 : 2 * m + 1 ≤ m * m := by
          have : 3 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
          omega
        calc (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          _ ≤ m * m + m * m := Nat.add_le_add_left h1 _
          _ = 2 * (m * m) := by omega
      calc 48 * (m + 1) * (m + 1) = 48 * ((m + 1) * (m + 1)) := by rw [Nat.mul_assoc]
        _ ≤ 48 * (2 * (m * m)) := Nat.mul_le_mul_left 48 hsq
        _ = 2 * (48 * m * m) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm 48 2, ← Nat.mul_assoc 48]
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left hih (by decide)
        _ = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    · have : m = 12 := by omega
      subst this; decide

/-- Master Bound 1 for Sylvester–Schur:
    if every prime dividing `L k n` is `≤ k`, then `(n + k) ^ k ≤ k ^ k * (n + k) ^ pi k`. -/
theorem ss_bound1 {k n : Nat} (hk : 1 ≤ k)
    (hcap : ∀ p, IsPrime p → p ∣ L k n → p ≤ k) :
    (n + k) ^ k ≤ k ^ k * (n + k) ^ pi k := by
  have hch_cap : ∀ p, IsPrime p → p ∣ choose (n + k) k → p ≤ k :=
    fun p hp hdvd => hcap p hp (prime_dvd_choose_imp_dvd_L hp hdvd)
  have h1 := pow_le_pow_mul_choose n k
  have h2 := choose_le_pow_pi (m := n) (k := k) (P := k) (by omega) hch_cap
  exact Nat.le_trans h1 (Nat.mul_le_mul_left (k ^ k) h2)

/-- Master Bound 2 for Sylvester–Schur (Erdős 1934):
    if `k ≤ n` and every prime dividing `L k n` is `≤ k`, then
    `(2 * (n + k)) ^ k ≤ (2 * k + 1) * k ^ k * (n + k) ^ pi (isqrt (n + k)) * 4 ^ min k ((n + k) / 3)`. -/
theorem ss_bound2 {k n : Nat} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hcap : ∀ p, IsPrime p → p ∣ L k n → p ≤ k) :
    (2 * (n + k)) ^ k ≤
      (2 * k + 1) * k ^ k * (n + k) ^ pi (isqrt (n + k)) * 4 ^ min k ((n + k) / 3) := by
  have hch_cap : ∀ p, IsPrime p → p ∣ choose (n + k) k → p ≤ k :=
    fun p hp hdvd => hcap p hp (prime_dvd_choose_imp_dvd_L hp hdvd)
  have hvanish : ∀ p, IsPrime p → (n + k) / 3 < p → p ≤ k → n + k < p * p →
      vp p (choose (n + k) k) = 0 := by
    intro p hp hdiv hpk hp2
    exact vp_choose_eq_zero_of_third hp (by omega) hp2 (by omega) hpk (by omega)
  have h1 := two_mul_pow_le_choose hkn
  have h2 := choose_le_sqrt_mul_primorial (N := n + k) (K := k) (P := k) (Q := (n + k) / 3)
    (by omega) (by omega) hch_cap hvanish
  have h3 := primorial_le_four_pow (min k ((n + k) / 3))
  have h23 : choose (n + k) k ≤ (n + k) ^ pi (isqrt (n + k)) * 4 ^ min k ((n + k) / 3) :=
    Nat.le_trans h2 (Nat.mul_le_mul_left _ h3)
  calc (2 * (n + k)) ^ k ≤ (2 * k + 1) * k ^ k * choose (n + k) k := h1
    _ ≤ (2 * k + 1) * k ^ k * ((n + k) ^ pi (isqrt (n + k)) * 4 ^ min k ((n + k) / 3)) :=
        Nat.mul_le_mul_left _ h23
    _ = (2 * k + 1) * k ^ k * (n + k) ^ pi (isqrt (n + k)) * 4 ^ min k ((n + k) / 3) := by
        rw [← Nat.mul_assoc]

/-- Cancelled form of Bound 2: `(n + k) ^ k ≤ (2 * k + 1) * (2 * k) ^ k * (n + k) ^ pi (isqrt (n + k))`. -/
theorem ss_bound2_simple {k n : Nat} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hcap : ∀ p, IsPrime p → p ∣ L k n → p ≤ k) :
    (n + k) ^ k ≤ (2 * k + 1) * (2 * k) ^ k * (n + k) ^ pi (isqrt (n + k)) := by
  have hb := ss_bound2 hk hkn hcap
  have hmin : 4 ^ min k ((n + k) / 3) ≤ 4 ^ k :=
    Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _)
  have hb2 : (2 * (n + k)) ^ k ≤ (2 * k + 1) * k ^ k * (n + k) ^ pi (isqrt (n + k)) * 4 ^ k :=
    Nat.le_trans hb (Nat.mul_le_mul_left _ hmin)
  have h4k : 4 ^ k = 2 ^ k * 2 ^ k := by rw [← Nat.mul_pow]
  have h2M : (2 * (n + k)) ^ k = 2 ^ k * (n + k) ^ k := Nat.mul_pow 2 (n + k) k
  have h2k : (2 * k) ^ k = 2 ^ k * k ^ k := Nat.mul_pow 2 k k
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  rw [h2M, h4k] at hb2
  have hre : (2 * k + 1) * k ^ k * (n + k) ^ pi (isqrt (n + k)) * (2 ^ k * 2 ^ k) =
      2 ^ k * ((2 * k + 1) * (2 * k) ^ k * (n + k) ^ pi (isqrt (n + k))) := by
    rw [h2k]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hre] at hb2
  exact Nat.le_of_mul_le_mul_left hb2 hpos

/-- Subcase 1: `k ≥ 13` and `n + k ≥ k * k` contradicts `hcap`. -/
private theorem ss_subcase_sq {k n : Nat} (hk : 13 ≤ k) (hM : k * k ≤ n + k)
    (hcap : ∀ p, IsPrime p → p ∣ L k n → p ≤ k) : False := by
  have hb := ss_bound1 (by omega) hcap
  have hpi : pi k ≤ k / 3 + 2 := pi_le_div_three_add_two k
  have hsub : k < 2 * (k - pi k) := by omega
  have hMpos : 0 < (n + k) ^ pi k := Nat.pow_pos (by omega)
  have hlt1 : k ^ k < k ^ (2 * (k - pi k)) := pow_lt_pow_right (by omega) hsub
  have hle2 : k ^ (2 * (k - pi k)) ≤ (n + k) ^ (k - pi k) := by
    rw [Nat.pow_mul, Nat.pow_two]
    exact Nat.pow_le_pow_left hM _
  have hlt3 : k ^ k < (n + k) ^ (k - pi k) := Nat.lt_of_lt_of_le hlt1 hle2
  have hlt4 : k ^ k * (n + k) ^ pi k < (n + k) ^ (k - pi k) * (n + k) ^ pi k :=
    Nat.mul_lt_mul_of_pos_right hlt3 hMpos
  rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)] at hlt4
  omega

/-- Subcase 2: `k ≥ 1500`, `n + k < k * k`, `(n + k)^2 ≥ 16 * k^3` contradicts `hcap`. -/
private theorem ss_subcase_2 {k n : Nat} (hk : 1500 ≤ k) (hkn : k ≤ n)
    (hM_hi : n + k < k * k) (hM_lo : 16 * k ^ 3 ≤ (n + k) ^ 2)
    (hcap : ∀ p, IsPrime p → p ∣ L k n → p ≤ k) : False := by
  let M := n + k
  let s := isqrt M
  have hs_lt : s < k := by
    have hsq : s * s ≤ n + k := isqrt_sq_le M
    apply Classical.byContradiction
    intro hge
    have hks : k ≤ s := Nat.le_of_not_lt hge
    have : k * k ≤ s * s := Nat.mul_le_mul hks hks
    omega
  have hpi_s : pi s ≤ k / 3 + 2 :=
    Nat.le_trans (pi_le_div_three_add_two s) (by omega)
  let e := k - pi s
  have hb := ss_bound2_simple (by omega) hkn hcap
  have hM_e : M ^ e ≤ (2 * k + 1) * (2 * k) ^ k := by
    have hpos : 0 < M ^ pi s := Nat.pow_pos (by omega)
    have hmul : M ^ e * M ^ pi s ≤ (2 * k + 1) * (2 * k) ^ k * M ^ pi s := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      exact hb
    exact le_of_mul_le_mul_right hmul hpos
  have hsq_e : (M ^ 2) ^ e ≤ ((2 * k + 1) * (2 * k) ^ k) ^ 2 := by
    rw [← Nat.pow_mul, Nat.mul_comm 2 e, Nat.pow_mul]
    exact Nat.pow_le_pow_left hM_e 2
  have h16_le : (16 * k ^ 3) ^ e ≤ ((2 * k + 1) * (2 * k) ^ k) ^ 2 :=
    Nat.le_trans (Nat.pow_le_pow_left hM_lo e) hsq_e
  have hlhs : (16 * k ^ 3) ^ e = 4 ^ (2 * e) * k ^ (3 * e) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, show (16 : Nat) = 4 ^ 2 by decide, ← Nat.pow_mul]
  have hrhs : ((2 * k + 1) * (2 * k) ^ k) ^ 2 = (2 * k + 1) ^ 2 * 4 ^ k * k ^ (2 * k) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow, show 2 ^ (k * 2) = 4 ^ k by
      rw [Nat.mul_comm, two_pow_two_mul], Nat.mul_comm k 2]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hlhs, hrhs] at h16_le
  have h3e : 2 * k ≤ 3 * e + 6 := by omega
  have hk_pow : k ^ (2 * k) ≤ k ^ (3 * e) * k ^ 6 := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) h3e
  have hstep : 4 ^ (2 * e) * k ^ (3 * e) ≤ (2 * k + 1) ^ 2 * 4 ^ k * (k ^ (3 * e) * k ^ 6) :=
    Nat.le_trans h16_le (Nat.mul_le_mul_left _ hk_pow)
  have h4_le : 4 ^ (2 * e - k) ≤ (2 * k + 1) ^ 2 * k ^ 6 := by
    have hpos : 0 < 4 ^ k * k ^ (3 * e) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
    have hmul : 4 ^ (2 * e - k) * (4 ^ k * k ^ (3 * e)) ≤
        ((2 * k + 1) ^ 2 * k ^ 6) * (4 ^ k * k ^ (3 * e)) := by
      have h1 : 4 ^ (2 * e - k) * (4 ^ k * k ^ (3 * e)) = 4 ^ (2 * e) * k ^ (3 * e) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have h2 : (2 * k + 1) ^ 2 * k ^ 6 * (4 ^ k * k ^ (3 * e)) =
          (2 * k + 1) ^ 2 * 4 ^ k * (k ^ (3 * e) * k ^ 6) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [h1, h2]
      exact hstep
    exact le_of_mul_le_mul_right hmul hpos
  have h3k8 : (2 * k + 1) ^ 2 * k ^ 6 < (3 * k) ^ 8 := by
    have h1 : 2 * k + 1 < 3 * k := by omega
    have h2 : (2 * k + 1) ^ 2 < (3 * k) ^ 2 := pow_lt_pow_left h1 (by decide)
    have h3 : k ^ 6 ≤ (3 * k) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have h4 : (2 * k + 1) ^ 2 * k ^ 6 < (3 * k) ^ 2 * (3 * k) ^ 6 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h3)
        (Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by omega)))
    rwa [← Nat.pow_add] at h4
  let q := (2 * (2 * e - k)) / 8
  have hq13 : 13 ≤ q := by omega
  have h3k_lt : 3 * k < 2 ^ q := by
    have h40q : 3 * k ≤ 40 * q * q := by
      have h4 : 40 * 13 * q ≤ 40 * q * q := by
        have := Nat.mul_le_mul_left (40 * q) hq13
        rw [Nat.mul_assoc 40 13 q, Nat.mul_comm 13 q, ← Nat.mul_assoc]
        exact this
      omega
    exact Nat.lt_of_le_of_lt h40q (mul_sq_lt_two_pow hq13)
  have hpow8 : (3 * k) ^ 8 < 4 ^ (2 * e - k) := by
    have h1 : (3 * k) ^ 8 < (2 ^ q) ^ 8 := pow_lt_pow_left h3k_lt (by decide)
    have h2 : (2 ^ q) ^ 8 ≤ 4 ^ (2 * e - k) := by
      rw [← Nat.pow_mul, ← two_pow_two_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_lt_of_le h1 h2
  omega

/-- Subcase 3: `k ≥ 1500`, `(n + k)^2 < 16 * k^3`, `(n + k)^3 ≥ 16 * k^4` contradicts `hcap`. -/
private theorem ss_subcase_3 {k n : Nat} (hk : 1500 ≤ k) (hkn : k ≤ n)
    (hM_hi : (n + k) ^ 2 < 16 * k ^ 3) (hM_lo : 16 * k ^ 4 ≤ (n + k) ^ 3)
    (hcap : ∀ p, IsPrime p → p ∣ L k n → p ≤ k) : False := by
  let M := n + k
  let s := isqrt M
  have hs_le : s ≤ k / 2 := by
    apply isqrt_le_of_lt_sq
    have h2 : 16 * k ^ 3 ≤ ((k / 2 + 1) * (k / 2 + 1)) ^ 2 := by
      have h3 : k ≤ 2 * (k / 2 + 1) := by omega
      have h4 : k ^ 4 ≤ 16 * ((k / 2 + 1) * (k / 2 + 1)) ^ 2 := by
        have ha : k ^ 4 ≤ (2 * (k / 2 + 1)) ^ 4 := Nat.pow_le_pow_left h3 4
        have hb : (2 * (k / 2 + 1)) ^ 4 = 16 * ((k / 2 + 1) * (k / 2 + 1)) ^ 2 := by
          rw [Nat.mul_pow, show (2 : Nat) ^ 4 = 16 by decide,
              show ((k / 2 + 1) * (k / 2 + 1)) ^ 2 = (k / 2 + 1) ^ 4 by
                rw [← Nat.pow_two, ← Nat.pow_mul]]
        omega
      have h5 : 256 * k ^ 3 ≤ k ^ 4 := by
        rw [show k ^ 4 = k * k ^ 3 by rw [Nat.pow_succ, Nat.mul_comm]]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hM2 : M ^ 2 < ((k / 2 + 1) * (k / 2 + 1)) ^ 2 := Nat.lt_of_lt_of_le hM_hi h2
    apply Classical.byContradiction
    intro hge
    have hge' : (k / 2 + 1) * (k / 2 + 1) ≤ M := Nat.le_of_not_lt hge
    have := Nat.pow_le_pow_left hge' 2
    omega
  have hpi_s : pi s ≤ k / 6 + 2 :=
    Nat.le_trans (pi_le_div_three_add_two s) (by omega)
  let e := k - pi s
  have hb := ss_bound2_simple (by omega) hkn hcap
  have hM_e : M ^ e ≤ (2 * k + 1) * (2 * k) ^ k := by
    have hpos : 0 < M ^ pi s := Nat.pow_pos (by omega)
    have hmul : M ^ e * M ^ pi s ≤ (2 * k + 1) * (2 * k) ^ k * M ^ pi s := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      exact hb
    exact le_of_mul_le_mul_right hmul hpos
  have hcube : (M ^ 3) ^ e ≤ ((2 * k + 1) * (2 * k) ^ k) ^ 3 := by
    rw [← Nat.pow_mul, Nat.mul_comm 3 e, Nat.pow_mul]
    exact Nat.pow_le_pow_left hM_e 3
  have h2k4 : (2 * k) ^ 4 = 16 * k ^ 4 := by rw [Nat.mul_pow]
  have hstep : (2 * k) ^ (4 * e) ≤ (2 * k + 1) ^ 3 * (2 * k) ^ (3 * k) := by
    rw [Nat.pow_mul, h2k4]
    have h1 := Nat.le_trans (Nat.pow_le_pow_left hM_lo e) hcube
    have hrhs : ((2 * k + 1) * (2 * k) ^ k) ^ 3 = (2 * k + 1) ^ 3 * (2 * k) ^ (3 * k) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 3]
    rwa [hrhs] at h1
  have h4e : 3 * k + 4 ≤ 4 * e := by omega
  have hstep2 : (2 * k) ^ (3 * k) * (2 * k) ^ 4 ≤ (2 * k + 1) ^ 3 * (2 * k) ^ (3 * k) := by
    rw [← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) h4e) hstep
  have hcancel : (2 * k) ^ 4 ≤ (2 * k + 1) ^ 3 := by
    rw [Nat.mul_comm ((2 * k) ^ (3 * k))] at hstep2
    exact le_of_mul_le_mul_right hstep2 (Nat.pow_pos (by omega))
  have h1 : (2 * k + 1) ^ 3 ≤ (3 * k) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (3 * k) ^ 3 = 27 * k ^ 3 := by rw [Nat.mul_pow]
  have h3 : 27 * k ^ 3 < 16 * k ^ 4 := by
    have hre : 16 * k ^ 4 = (16 * k) * k ^ 3 := by
      rw [Nat.pow_succ, Nat.mul_comm (k ^ 3) k, ← Nat.mul_assoc]
    rw [hre]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  omega

/-- Subcase 4: `k ≥ 1500`, `16 * k ≤ n + k`, `(n + k)^3 < 16 * k^4` contradicts `hcap`. -/
private theorem ss_subcase_4 {k n : Nat} (hk : 1500 ≤ k) (hkn : k ≤ n)
    (hM_lo : 16 * k ≤ n + k) (hM_hi : (n + k) ^ 3 < 16 * k ^ 4)
    (hcap : ∀ p, IsPrime p → p ∣ L k n → p ≤ k) : False := by
  let M := n + k
  let s := isqrt M
  have hb := ss_bound2_simple (by omega) hkn hcap
  have h8 : (8 * (2 * k)) ^ k ≤ M ^ k := Nat.pow_le_pow_left (by omega) k
  have h8' : 2 ^ (3 * k) * (2 * k) ^ k ≤ M ^ k := by
    rwa [Nat.mul_pow, show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_mul] at h8
  have hle1 : 2 ^ (3 * k) * (2 * k) ^ k ≤ (2 * k + 1) * (2 * k) ^ k * M ^ pi s :=
    Nat.le_trans h8' hb
  have hle2 : 2 ^ (3 * k) ≤ (2 * k + 1) * M ^ pi s := by
    have hre : (2 * k + 1) * (2 * k) ^ k * M ^ pi s = ((2 * k + 1) * M ^ pi s) * (2 * k) ^ k := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hre] at hle1
    exact le_of_mul_le_mul_right hle1 (Nat.pow_pos (by omega))
  have hM_le_k2 : M ≤ k * k := by
    apply Classical.byContradiction
    intro hgt
    have h1 : k * k ≤ M := Nat.le_of_not_ge hgt
    have h2 : (k * k) ^ 3 ≤ (n + k) ^ 3 := Nat.pow_le_pow_left h1 3
    have h3 : (k * k) ^ 3 = k ^ 2 * k ^ 4 := by
      rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add]
    have h4 : 16 * k ^ 4 ≤ k ^ 2 * k ^ 4 :=
      Nat.mul_le_mul_right _ (by
        have : 16 ≤ k * k := Nat.le_trans (by decide : 16 ≤ 1500 * 1500) (Nat.mul_le_mul hk hk)
        rwa [Nat.pow_two])
    omega
  have h2k1_le : 2 * k + 1 ≤ k ^ 2 := by
    have : 4 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    rw [Nat.pow_two]; omega
  let t := 2 * pi s + 2
  have h2_le_kt : 2 ^ (3 * k) ≤ k ^ t := by
    have h1 : M ^ pi s ≤ (k ^ 2) ^ pi s := Nat.pow_le_pow_left (by rwa [Nat.pow_two]) _
    have h2 : (2 * k + 1) * M ^ pi s ≤ k ^ 2 * (k ^ 2) ^ pi s := Nat.mul_le_mul h2k1_le h1
    rw [← Nat.pow_mul, ← Nat.pow_add, show 2 + 2 * pi s = t by omega] at h2
    exact Nat.le_trans hle2 h2
  have hs3 : s ^ 3 < 4 * k ^ 2 := by
    have h1 : (s ^ 3) ^ 2 ≤ (n + k) ^ 3 := by
      rw [← Nat.pow_mul, show 3 * 2 = 2 * 3 by decide, Nat.pow_mul, Nat.pow_two]
      exact Nat.pow_le_pow_left (isqrt_sq_le M) 3
    have h2 : (4 * k ^ 2) ^ 2 = 16 * k ^ 4 := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    apply Classical.byContradiction
    intro hge
    have h3 : (4 * k ^ 2) ^ 2 ≤ (s ^ 3) ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
    omega
  have ht_bound : 3 * t ≤ 2 * s + 18 := by
    have := pi_le_div_three_add_two s
    omega
  have hs_lo : 18 ≤ s := by
    apply Classical.byContradiction
    intro hlt
    have h1 : s + 1 ≤ 18 := by omega
    have h2 : n + k < (s + 1) * (s + 1) := lt_succ_isqrt_sq M
    have h3 : (s + 1) * (s + 1) ≤ 18 * 18 := Nat.mul_le_mul h1 h1
    omega
  have ht_le_s : t ≤ s := by omega
  have ht_10 : 10 * t ≤ 3 * k := by
    have h1 : (10 * t) ^ 3 ≤ (10 * s) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (10 * s) ^ 3 = 1000 * s ^ 3 := by rw [Nat.mul_pow]
    have h3 : 1000 * s ^ 3 < 4000 * k ^ 2 := by
      have := Nat.mul_lt_mul_of_pos_left hs3 (by decide : 0 < 1000)
      omega
    have h4 : 4000 * k ^ 2 ≤ (3 * k) ^ 3 := by
      have hre : (3 * k) ^ 3 = (27 * k) * k ^ 2 := by
        rw [Nat.mul_pow, show (3 : Nat) ^ 3 = 27 by decide, Nat.pow_succ, Nat.mul_comm (k ^ 2) k,
            ← Nat.mul_assoc]
      rw [hre]
      exact Nat.mul_le_mul_right _ (by omega)
    exact le_of_pow_le_pow (t := 3) (by decide) (by omega)
  let q := 3 * k / t
  have hq10 : 10 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hk_le_q3 : k ≤ q ^ 3 := by
    have h11q : 10 * (q + 1) ≤ 11 * q := by omega
    have hqt : 3 * k < t * (q + 1) := by
      have htpos : 0 < t := by omega
      have hdiv : t * q + 3 * k % t = 3 * k := Nat.div_add_mod (3 * k) t
      have hmod : 3 * k % t < t := Nat.mod_lt (3 * k) htpos
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h1 : 30 * k < t * (11 * q) := by
      have := Nat.mul_lt_mul_of_pos_left hqt (by decide : 0 < 10)
      have h2 : 10 * (t * (q + 1)) ≤ t * (11 * q) := by
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left t h11q
      omega
    have hpow : (30 * k) ^ 3 < (t * (11 * q)) ^ 3 := pow_lt_pow_left h1 (by decide)
    have hlhs : (30 * k) ^ 3 = 27000 * k ^ 3 := by rw [Nat.mul_pow]
    have hrhs : (t * (11 * q)) ^ 3 = 1331 * t ^ 3 * q ^ 3 := by
      rw [Nat.mul_pow, Nat.mul_pow, show (11 : Nat) ^ 3 = 1331 by decide]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hlhs, hrhs] at hpow
    have ht3 : 1331 * t ^ 3 < 27000 * k ^ 2 := by
      have h1 : t ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left ht_le_s 3
      have h2 : 1331 * t ^ 3 < 1331 * (4 * k ^ 2) :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 1331 h1) (Nat.mul_lt_mul_of_pos_left hs3 (by decide))
      omega
    have hfin : 27000 * k ^ 3 < 27000 * k ^ 2 * q ^ 3 :=
      Nat.lt_of_lt_of_le hpow (Nat.mul_le_mul_right (q ^ 3) (Nat.le_of_lt ht3))
    have hre : 27000 * k ^ 3 = (27000 * k ^ 2) * k := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hre] at hfin
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hfin)
  have hk_lt_2q : k < 2 ^ q := Nat.lt_of_le_of_lt hk_le_q3 (pow_three_lt_two_pow hq10)
  have hkt_lt : k ^ t < (2 ^ q) ^ t := pow_lt_pow_left hk_lt_2q (by omega)
  have h2qt : (2 ^ q) ^ t ≤ 2 ^ (3 * k) := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self (3 * k) t)
  omega

/-- Subcase 5: `k ≥ 1500`, `4 * k ≤ n + k`, `n + k < 16 * k` contradicts `hcap`. -/
private theorem ss_subcase_5 {k n : Nat} (hk : 1500 ≤ k) (hkn : k ≤ n)
    (hM_lo : 4 * k ≤ n + k) (hM_hi : n + k < 16 * k)
    (hcap : ∀ p, IsPrime p → p ∣ L k n → p ≤ k) : False := by
  let M := n + k
  let s := isqrt M
  have hb := ss_bound2_simple (by omega) hkn hcap
  have h2 : (2 * (2 * k)) ^ k ≤ M ^ k := Nat.pow_le_pow_left (by omega) k
  rw [Nat.mul_pow] at h2
  have hle1 : 2 ^ k * (2 * k) ^ k ≤ (2 * k + 1) * (2 * k) ^ k * M ^ pi s :=
    Nat.le_trans h2 hb
  have hle2 : 2 ^ k ≤ (2 * k + 1) * M ^ pi s := by
    have hre : (2 * k + 1) * (2 * k) ^ k * M ^ pi s = ((2 * k + 1) * M ^ pi s) * (2 * k) ^ k := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hre] at hle1
    exact le_of_mul_le_mul_right hle1 (Nat.pow_pos (by omega))
  let t := pi s + 1
  have h2k_le : 2 ^ k ≤ (16 * k) ^ t := by
    have h1 : (2 * k + 1) * M ^ pi s ≤ (16 * k) * (16 * k) ^ pi s :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    rw [Nat.mul_comm (16 * k), ← Nat.pow_succ] at h1
    exact Nat.le_trans hle2 h1
  have hs2 : s * s < 16 * k := Nat.lt_of_le_of_lt (isqrt_sq_le M) hM_hi
  have hs_lo : 70 ≤ s := by
    apply Classical.byContradiction
    intro hlt
    have h1 : s + 1 ≤ 70 := by omega
    have h2 : n + k < (s + 1) * (s + 1) := lt_succ_isqrt_sq M
    have h3 : (s + 1) * (s + 1) ≤ 70 * 70 := Nat.mul_le_mul h1 h1
    omega
  have h3t : 3 * t ≤ s + 9 := by
    have := pi_le_div_three_add_two s
    omega
  have h21t : 21 * t ≤ 8 * s := by omega
  have ht17 : 17 * t ≤ k := by
    have h1 : (17 * 21 * t) ^ 2 ≤ (17 * 8 * s) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (17 * 8 * s) ^ 2 = 18496 * (s * s) := by
      rw [Nat.pow_two]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have h3 : 18496 * (s * s) < 18496 * (16 * k) := Nat.mul_lt_mul_of_pos_left hs2 (by decide)
    have h4 : 18496 * (16 * k) ≤ (21 * k) ^ 2 := by
      rw [Nat.pow_two, show 21 * k * (21 * k) = (441 * k) * k by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
      have : 295936 ≤ 441 * k := by omega
      have := Nat.mul_le_mul_right k this
      omega
    have h5 : (17 * 21 * t) ^ 2 ≤ (21 * k) ^ 2 := by omega
    have h6 := le_of_pow_le_pow (t := 2) (by decide) h5
    omega
  let q := k / t
  have hq17 : 17 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h16k_le : 16 * k ≤ q ^ 4 := by
    have h18q : 17 * (q + 1) ≤ 18 * q := by omega
    have hqt : k < t * (q + 1) := by
      have hdiv : t * q + k % t = k := Nat.div_add_mod k t
      have hmod : k % t < t := Nat.mod_lt k (by omega)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h1 : 17 * k < t * (18 * q) := by
      have := Nat.mul_lt_mul_of_pos_left hqt (by decide : 0 < 17)
      have h2 : 17 * (t * (q + 1)) ≤ t * (18 * q) := by
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left t h18q
      omega
    have hpow : (17 * k) ^ 4 < (t * (18 * q)) ^ 4 := pow_lt_pow_left h1 (by decide)
    have hlhs : (17 * k) ^ 4 = 83521 * k ^ 4 := by rw [Nat.mul_pow]
    have hrhs : (t * (18 * q)) ^ 4 = 104976 * t ^ 4 * q ^ 4 := by
      rw [Nat.mul_pow, Nat.mul_pow, show (18 : Nat) ^ 4 = 104976 by decide]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hlhs, hrhs] at hpow
    have ht4 : 21 ^ 4 * t ^ 4 < 1048576 * k ^ 2 := by
      have h1 : (21 * t) ^ 4 ≤ (8 * s) ^ 4 := Nat.pow_le_pow_left h21t 4
      rw [Nat.mul_pow, Nat.mul_pow] at h1
      have h2 : s ^ 4 = (s * s) ^ 2 := by
        rw [Nat.pow_two, show s ^ 4 = s ^ 2 * s ^ 2 by rw [← Nat.pow_add], Nat.pow_two]
      have h3 : (s * s) ^ 2 < (16 * k) ^ 2 := pow_lt_pow_left hs2 (by decide)
      have h4 : (16 * k) ^ 2 = 256 * k ^ 2 := by rw [Nat.mul_pow]
      rw [h2] at h1
      have h5 : 8 ^ 4 * (s * s) ^ 2 < 8 ^ 4 * (256 * k ^ 2) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
      omega
    have hpow2 : 194481 * (83521 * k ^ 4) < 104976 * (21 ^ 4 * t ^ 4) * q ^ 4 := by
      have := Nat.mul_lt_mul_of_pos_left hpow (by decide : 0 < 194481)
      have hre : 194481 * (104976 * t ^ 4 * q ^ 4) = 104976 * (21 ^ 4 * t ^ 4) * q ^ 4 := by
        rw [show (21 : Nat) ^ 4 = 194481 by decide]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      omega
    have hpow3 : 194481 * (83521 * k ^ 4) < 104976 * (1048576 * k ^ 2) * q ^ 4 :=
      Nat.lt_of_lt_of_le hpow2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt ht4)))
    have hcoef : 16 * (104976 * 1048576) ≤ 194481 * 83521 * k := by omega
    have hfin : (104976 * 1048576 * k ^ 2) * (16 * k) < (104976 * 1048576 * k ^ 2) * q ^ 4 := by
      have h1 : (104976 * 1048576 * k ^ 2) * (16 * k) ≤ 194481 * (83521 * k ^ 4) := by
        have hre1 : (104976 * 1048576 * k ^ 2) * (16 * k) = (16 * (104976 * 1048576)) * k ^ 3 := by
          rw [show k ^ 3 = k ^ 2 * k by rw [Nat.pow_succ]]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hre2 : 194481 * (83521 * k ^ 4) = (194481 * 83521 * k) * k ^ 3 := by
          rw [show k ^ 4 = k * k ^ 3 by rw [Nat.pow_succ, Nat.mul_comm]]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [hre1, hre2]
        exact Nat.mul_le_mul_right _ hcoef
      have hre3 : 104976 * (1048576 * k ^ 2) * q ^ 4 = (104976 * 1048576 * k ^ 2) * q ^ 4 := by
        rw [← Nat.mul_assoc 104976 1048576]
      omega
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hfin)
  have h16k_lt : 16 * k < 2 ^ q := Nat.lt_of_le_of_lt h16k_le (pow_four_lt_two_pow hq17)
  have hpow_lt : (16 * k) ^ t < (2 ^ q) ^ t := pow_lt_pow_left h16k_lt (by omega)
  have h2qt : (2 ^ q) ^ t ≤ 2 ^ k := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self k t)
  omega

/-- Subcase 6: `k ≥ 1500`, `2 * k ≤ n + k`, `n + k < 4 * k` contradicts `hcap`. -/
private theorem ss_subcase_6 {k n : Nat} (hk : 1500 ≤ k) (hkn : k ≤ n)
    (_hM_lo : 2 * k ≤ n + k) (hM_hi : n + k < 4 * k)
    (hcap : ∀ p, IsPrime p → p ∣ L k n → p ≤ k) : False := by
  let M := n + k
  let s := isqrt M
  have hb := ss_bound2 (by omega) hkn hcap
  have h2k_le : 2 ^ k ≤ (4 * k) ^ (4 * (pi s + 1)) := by
    have hfac : (2 * k + 1) * M ^ pi s ≤ (4 * k) ^ (pi s + 1) := by
      have h1 : (2 * k + 1) * M ^ pi s ≤ (4 * k) * (4 * k) ^ pi s :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      rwa [Nat.mul_comm (4 * k), ← Nat.pow_succ] at h1
    have hb' : (2 * M) ^ k ≤ k ^ k * 4 ^ min k (M / 3) * (4 * k) ^ (pi s + 1) := by
      have hre : (2 * k + 1) * k ^ k * M ^ pi s * 4 ^ min k (M / 3) =
          k ^ k * 4 ^ min k (M / 3) * ((2 * k + 1) * M ^ pi s) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hre] at hb
      exact Nat.le_trans hb (Nat.mul_le_mul_left _ hfac)
    by_cases h5 : 5 * k ≤ 2 * M
    · have hmin : 4 ^ min k (M / 3) ≤ 4 ^ k :=
        Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _)
      have h1 : (5 * k) ^ k ≤ k ^ k * 4 ^ k * (4 * k) ^ (pi s + 1) :=
        Nat.le_trans (Nat.pow_le_pow_left h5 k)
          (Nat.le_trans hb' (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmin)))
      rw [Nat.mul_pow] at h1
      have h2 : 5 ^ k ≤ 4 ^ k * (4 * k) ^ (pi s + 1) := by
        have hre1 : k ^ k * 4 ^ k * (4 * k) ^ (pi s + 1) = (4 ^ k * (4 * k) ^ (pi s + 1)) * k ^ k := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [hre1] at h1
        exact le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))
      have h4th : (5 ^ k) ^ 4 ≤ (4 ^ k * (4 * k) ^ (pi s + 1)) ^ 4 := Nat.pow_le_pow_left h2 4
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
          Nat.mul_comm k 4, Nat.mul_comm (pi s + 1) 4, Nat.pow_mul, Nat.pow_mul] at h4th
      have h512 : 2 ^ k * (4 ^ 4) ^ k ≤ (5 ^ 4) ^ k := by
        rw [← Nat.mul_pow]
        exact Nat.pow_le_pow_left (by decide) k
      have hfin := Nat.le_trans h512 h4th
      rw [Nat.mul_comm (2 ^ k)] at hfin
      exact Nat.le_of_mul_le_mul_left hfin (Nat.pow_pos (by decide))
    · have hmin : 4 ^ min k (M / 3) ≤ 4 ^ (M / 3) :=
        Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
      have h1 : (4 * k) ^ k ≤ k ^ k * 4 ^ (M / 3) * (4 * k) ^ (pi s + 1) :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega) k)
          (Nat.le_trans hb' (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmin)))
      rw [Nat.mul_pow] at h1
      have h2 : 4 ^ k ≤ 4 ^ (M / 3) * (4 * k) ^ (pi s + 1) := by
        have hre1 : k ^ k * 4 ^ (M / 3) * (4 * k) ^ (pi s + 1) =
            (4 ^ (M / 3) * (4 * k) ^ (pi s + 1)) * k ^ k := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [hre1] at h1
        exact le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))
      have h6th : (4 ^ k) ^ 6 ≤ (4 ^ (M / 3) * (4 * k) ^ (pi s + 1)) ^ 6 := Nat.pow_le_pow_left h2 6
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h6th
      have hM3 : 4 ^ (M / 3 * 6) ≤ 4 ^ (5 * k) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 4 ^ (5 * k) * 4 ^ k ≤ 4 ^ (5 * k) * (4 * k) ^ ((pi s + 1) * 6) := by
        rw [← Nat.pow_add, show 5 * k + k = k * 6 by omega]
        exact Nat.le_trans h6th (Nat.mul_le_mul_right _ hM3)
      have h4 : 4 ^ k ≤ (4 * k) ^ ((pi s + 1) * 6) :=
        Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by decide))
      have hsq : (2 ^ k) ^ 2 ≤ ((4 * k) ^ (3 * (pi s + 1))) ^ 2 := by
        rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k 2, two_pow_two_mul,
            show 3 * (pi s + 1) * 2 = (pi s + 1) * 6 by omega]
        exact h4
      have h5 := le_of_pow_le_pow (t := 2) (by decide) hsq
      exact Nat.le_trans h5 (Nat.pow_le_pow_right (by omega) (by omega))
  let t := 4 * (pi s + 1)
  have h2k_le' : 2 ^ k ≤ (4 * k) ^ t := h2k_le
  have hs2 : s * s < 4 * k := Nat.lt_of_le_of_lt (isqrt_sq_le M) hM_hi
  have hs_lo : 54 ≤ s := by
    apply Classical.byContradiction
    intro hlt
    have h1 : s + 1 ≤ 54 := by omega
    have h2 : n + k < (s + 1) * (s + 1) := lt_succ_isqrt_sq M
    have h3 : (s + 1) * (s + 1) ≤ 54 * 54 := Nat.mul_le_mul h1 h1
    omega
  have h3t : 3 * t ≤ 4 * s + 36 := by
    have := pi_le_div_three_add_two s
    omega
  have h9t : 9 * t ≤ 14 * s := by omega
  have ht13 : 13 * t ≤ k := by
    have h1 : 39 * t ≤ 52 * s + 468 := by omega
    have h2 : (52 * s) ^ 2 < (3 * k - 468) ^ 2 := by
      have ha : (52 * s) ^ 2 = 2704 * (s * s) := by
        rw [Nat.pow_two]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hb' : 2704 * (s * s) < 10816 * k := by
        have := Nat.mul_lt_mul_of_pos_left hs2 (by decide : 0 < 2704)
        omega
      let d := k - 1500
      have hkd : k = 1500 + d := by omega
      have hc : 10816 * k ≤ (3 * k - 468) ^ 2 := by
        rw [hkd, show 3 * (1500 + d) - 468 = 4032 + 3 * d by omega, Nat.pow_two]
        have hexp : (4032 + 3 * d) * (4032 + 3 * d) = 16257024 + 24192 * d + 9 * (d * d) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have h33 : 3 * d * (3 * d) = 9 * (d * d) := by
            calc 3 * d * (3 * d) = (3 * 3) * (d * d) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              _ = 9 * (d * d) := rfl
          omega
        omega
      omega
    have h3 : 52 * s ≤ 3 * k - 468 := le_of_pow_le_pow (t := 2) (by decide) (Nat.le_of_lt h2)
    omega
  let q := k / t
  have hq13 : 13 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h4k_le : 4 * k ≤ 48 * q * q := by
    have h14q : 13 * (q + 1) ≤ 14 * q := by omega
    have hqt : k < t * (q + 1) := by
      have hdiv : t * q + k % t = k := Nat.div_add_mod k t
      have hmod : k % t < t := Nat.mod_lt k (by omega)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h1 : 13 * k < t * (14 * q) := by
      have := Nat.mul_lt_mul_of_pos_left hqt (by decide : 0 < 13)
      have h2 : 13 * (t * (q + 1)) ≤ t * (14 * q) := by
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left t h14q
      omega
    have hsq : (13 * k) ^ 2 < (t * (14 * q)) ^ 2 := pow_lt_pow_left h1 (by decide)
    have hlhs : (13 * k) ^ 2 = 169 * k ^ 2 := by rw [Nat.mul_pow]
    have hrhs : (t * (14 * q)) ^ 2 = 196 * t ^ 2 * q ^ 2 := by
      calc (t * (14 * q)) ^ 2 = t ^ 2 * (14 * q) ^ 2 := Nat.mul_pow t (14 * q) 2
        _ = t ^ 2 * (14 ^ 2 * q ^ 2) := by rw [Nat.mul_pow 14 q 2]
        _ = 196 * t ^ 2 * q ^ 2 := by
            rw [show (14 : Nat) ^ 2 = 196 by decide]
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hlhs, hrhs] at hsq
    have hsq2 : 81 * (169 * k ^ 2) < 196 * (9 * t) ^ 2 * q ^ 2 := by
      have hmul := Nat.mul_lt_mul_of_pos_left hsq (by decide : 0 < 81)
      have hre : 81 * (196 * t ^ 2 * q ^ 2) = 196 * (9 * t) ^ 2 * q ^ 2 := by
        calc 81 * (196 * t ^ 2 * q ^ 2) = 196 * (9 ^ 2 * t ^ 2) * q ^ 2 := by
              rw [show (9 : Nat) ^ 2 = 81 by decide]
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 196 * (9 * t) ^ 2 * q ^ 2 := by rw [Nat.mul_pow 9 t 2]
      omega
    have h9t2 : 196 * (9 * t) ^ 2 < 153664 * k := by
      have ha : (9 * t) ^ 2 ≤ (14 * s) ^ 2 := Nat.pow_le_pow_left h9t 2
      have hb' : (14 * s) ^ 2 = 196 * (s * s) := by
        rw [Nat.pow_two]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hc : 196 * (196 * (s * s)) < 196 * (196 * (4 * k)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hs2 (by decide)) (by decide)
      have hd : 196 * (9 * t) ^ 2 ≤ 196 * (196 * (s * s)) := by
        rw [← hb']; exact Nat.mul_le_mul_left 196 ha
      omega
    have hsq3 : 13689 * k ^ 2 < 153664 * k * q ^ 2 :=
      Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right (q ^ 2) (Nat.le_of_lt h9t2))
    have hsq4 : 13689 * k < 153664 * q ^ 2 := by
      have hre1 : 13689 * k ^ 2 = (13689 * k) * k := by rw [Nat.pow_two, Nat.mul_assoc]
      have hre2 : 153664 * k * q ^ 2 = (153664 * q ^ 2) * k := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hre1, hre2] at hsq3
      exact Nat.lt_of_mul_lt_mul_right hsq3
    have hq2 : q ^ 2 = q * q := Nat.pow_two q
    rw [hq2] at hsq4
    have h48 : 48 * q * q = 48 * (q * q) := Nat.mul_assoc 48 q q
    omega
  have h4k_lt : 4 * k < 2 ^ q := Nat.lt_of_le_of_lt h4k_le (mul48_sq_lt_two_pow hq13)
  have hpow_lt : (4 * k) ^ t < (2 ^ q) ^ t := pow_lt_pow_left h4k_lt (by omega)
  have h2qt : (2 ^ q) ^ t ≤ 2 ^ k := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self k t)
  omega

/-- Helper: if there is a prime `p` with `n < p ≤ n + k` and `k ≤ n`, then `k < p ∧ p ∣ L k n`. -/
private theorem prime_in_block_gives_ss {k n p : Nat} (hkn : k ≤ n)
    (hp : IsPrime p) (h1 : n < p) (h2 : p ≤ n + k) :
    ∃ q, IsPrime q ∧ k < q ∧ q ∣ L k n := by
  refine ⟨p, hp, by omega, (prime_dvd_L_iff hp).mpr ⟨p - n, by omega, by omega, ?_⟩⟩
  rw [Nat.add_sub_cancel' (by omega)]
  exact Nat.dvd_refl p

/-- **Sylvester–Schur's Theorem** (1892 / 1929 / Erdős 1934), proved from scratch in pure Lean 4:
    for all `k ≥ 1` and `n ≥ k`, the block `{n + 1, ..., n + k}` contains a multiple of
    a prime `p > k`. -/
theorem sylvester_schur {k n : Nat} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ p, IsPrime p ∧ k < p ∧ p ∣ L k n := by
  apply Classical.byContradiction
  intro hno
  have hcap : ∀ p, IsPrime p → p ∣ L k n → p ≤ k := by
    intro p hp hdvd
    apply Classical.byContradiction
    intro hgt
    exact hno ⟨p, hp, Nat.lt_of_not_ge hgt, hdvd⟩
  by_cases hk1500 : 1500 ≤ k
  · -- Large k ≥ 1500: 6-subcase elementary algebraic proof
    by_cases h1 : k * k ≤ n + k
    · exact ss_subcase_sq (by omega) h1 hcap
    by_cases h2 : 16 * k ^ 3 ≤ (n + k) ^ 2
    · exact ss_subcase_2 hk1500 hkn (Nat.lt_of_not_ge h1) h2 hcap
    by_cases h3 : 16 * k ^ 4 ≤ (n + k) ^ 3
    · exact ss_subcase_3 hk1500 hkn (Nat.lt_of_not_ge h2) h3 hcap
    by_cases h4 : 16 * k ≤ n + k
    · exact ss_subcase_4 hk1500 hkn h4 (Nat.lt_of_not_ge h3) hcap
    by_cases h5 : 4 * k ≤ n + k
    · exact ss_subcase_5 hk1500 hkn h5 (Nat.lt_of_not_ge h4) hcap
    exact ss_subcase_6 hk1500 hkn (by omega) (Nat.lt_of_not_ge h5) hcap
  · by_cases hk120 : 120 ≤ k
    · -- Medium-large 120 ≤ k < 1500
      by_cases hM : k ^ 4 < (n + k) ^ 3
      · have h4pi : 4 * pi k ≤ k := four_mul_pi_le_of_range hk120 (by omega)
        have hb := ss_bound1 hk hcap
        have hpos : 0 < (n + k) ^ pi k := Nat.pow_pos (by omega)
        have hle : (n + k) ^ (k - pi k) ≤ k ^ k := by
          have hmul : (n + k) ^ (k - pi k) * (n + k) ^ pi k ≤ k ^ k * (n + k) ^ pi k := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            exact hb
          exact le_of_mul_le_mul_right hmul hpos
        have h4th : (n + k) ^ (4 * (k - pi k)) ≤ k ^ (4 * k) := by
          rw [Nat.mul_comm 4, Nat.pow_mul, Nat.mul_comm 4 k, Nat.pow_mul]
          exact Nat.pow_le_pow_left hle 4
        have h3k : 3 * k ≤ 4 * (k - pi k) := by omega
        have h1 : (n + k) ^ (3 * k) ≤ (n + k) ^ (4 * (k - pi k)) :=
          Nat.pow_le_pow_right (by omega) h3k
        have h2 : (k ^ 4) ^ k < ((n + k) ^ 3) ^ k := pow_lt_pow_left hM (by omega)
        rw [← Nat.pow_mul, ← Nat.pow_mul] at h2
        omega
      · have hn_hi : n + 120 ≤ 17167 := by
          have h1 : (n + k) ^ 3 ≤ 1499 ^ 4 :=
            Nat.le_trans (Nat.le_of_not_lt hM) (Nat.pow_le_pow_left (by omega) 4)
          have h2 : 1499 ^ 4 < 17167 ^ 3 := by decide
          have h3 : n + k ≤ 17167 := le_of_pow_le_pow (t := 3) (by decide) (by omega)
          omega
        rcases prime_in_block_step120 hk120 (by omega) hn_hi with ⟨p, hp, h1, h2⟩
        exact hno (prime_in_block_gives_ss hkn hp h1 h2)
    · by_cases hk44 : 44 ≤ k
      · -- 44 ≤ k < 120
        by_cases h1 : k * k ≤ n + k
        · exact ss_subcase_sq (by omega) h1 hcap
        · have hn_hi : n + 44 ≤ 14401 := by
            have : k * k ≤ 119 * 119 := Nat.mul_le_mul (by omega) (by omega)
            omega
          rcases prime_in_block_step44 hk44 (by omega) hn_hi with ⟨p, hp, h1, h2⟩
          exact hno (prime_in_block_gives_ss hkn hp h1 h2)
      · by_cases hk14 : 14 ≤ k
        · -- 14 ≤ k < 44
          by_cases hM : 265 ≤ n + k
          · have hb := ss_bound1 hk hcap
            have hsb := small_bound_14_44 hk14 (by omega)
            have hpi : pi k ≤ k := pi_le_self k
            have h1 : 265 ^ (k - pi k) ≤ (n + k) ^ (k - pi k) := Nat.pow_le_pow_left hM _
            have hlt : k ^ k * (n + k) ^ pi k < (n + k) ^ (k - pi k) * (n + k) ^ pi k :=
              Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le hsb h1) (Nat.pow_pos (by omega))
            rw [← Nat.pow_add, Nat.sub_add_cancel hpi] at hlt
            omega
          · rcases prime_in_block_step14 (n := n) (k := k) hk14 (by omega) (by omega) with ⟨p, hp, h1, h2⟩
            exact hno (prime_in_block_gives_ss hkn hp h1 h2)
        · -- 1 ≤ k < 14
          by_cases hM : 118 ≤ n + k
          · have hb := ss_bound1 hk hcap
            have hsb := small_bound_1_14 hk (by omega)
            have hpi : pi k ≤ k := pi_le_self k
            have h1 : 118 ^ (k - pi k) ≤ (n + k) ^ (k - pi k) := Nat.pow_le_pow_left hM _
            have hlt : k ^ k * (n + k) ^ pi k < (n + k) ^ (k - pi k) * (n + k) ^ pi k :=
              Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le hsb h1) (Nat.pow_pos (by omega))
            rw [← Nat.pow_add, Nat.sub_add_cancel hpi] at hlt
            omega
          · exact hno (sylvester_schur_tiny hk (by omega) hkn (by omega))

/-!
## Part 1: Adjacent-Block Closure of Erdős Problem #677
-/

/-- **Adjacent-Block Prime Cap**:
    If `L k (n + k) = L k n`, then every prime `p ∣ L (2 * k) n` satisfies `p ≤ 2 * k - 1`. -/
theorem adjacent_prime_cap {k n p : Nat} (heq : L k (n + k) = L k n)
    (hp : IsPrime p) (hdvd : p ∣ L (2 * k) n) : p ≤ 2 * k - 1 := by
  rw [L_two_mul, heq, Nat.lcm_self] at hdvd
  have hdvd1 : p ∣ L k n := hdvd
  have hdvd2 : p ∣ L k (n + k) := by rwa [heq]
  rcases (prime_dvd_L_iff hp).mp hdvd1 with ⟨j, hj1, hjk, hpj⟩
  rcases (prime_dvd_L_iff hp).mp hdvd2 with ⟨i, hi1, hik, hpi⟩
  have hlt : n + j < n + k + i := by omega
  have hdiff : p ∣ (n + k + i) - (n + j) := by
    rcases hpj with ⟨a, ha⟩
    rcases hpi with ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    rw [Nat.mul_sub_left_distrib, ← ha, ← hb]
  have hpos : 0 < (n + k + i) - (n + j) := by omega
  have hle : p ≤ (n + k + i) - (n + j) := Nat.le_of_dvd hpos hdiff
  omega

/-- **Erdős Problem #677 for Adjacent Blocks** (`D = k`):
    For all `k ≥ 1` and all `n : Nat`, `L k (n + k) ≠ L k n`.
    100% unconditional, elementary, and `Init`-only. -/
theorem erdos_677_adjacent_all_k {k n : Nat} (hk : 1 ≤ k) :
    L k (n + k) ≠ L k n := by
  intro heq
  by_cases hn : n < 2 * k
  · let M := (n + 2 * k) / 2
    have hM1 : 1 ≤ M := by omega
    rcases bertrand_postulate hM1 with ⟨p, hp, hMp, hp2M⟩
    have hnp : n < p := by omega
    have hpn2k : p ≤ n + 2 * k := by omega
    have h2p : n + 2 * k < 2 * p := by omega
    by_cases hmid : p ≤ n + k
    · have hd1 : p ∣ L k n := by
        refine (prime_dvd_L_iff hp).mpr ⟨p - n, by omega, by omega, ?_⟩
        rw [Nat.add_sub_cancel' (by omega)]
        exact Nat.dvd_refl p
      have hd2 : p ∣ L k (n + k) := by rwa [heq]
      rcases (prime_dvd_L_iff hp).mp hd2 with ⟨i, hi1, hik, ⟨c, hc⟩⟩
      have hc0 : c ≠ 0 := by
        intro hc0; rw [hc0, Nat.mul_zero] at hc; omega
      have hc1 : c ≠ 1 := by
        intro hc1; rw [hc1, Nat.mul_one] at hc; omega
      have hc2 : 2 ≤ c := by omega
      have : 2 * p ≤ n + k + i := by
        calc 2 * p = p * 2 := Nat.mul_comm 2 p
          _ ≤ p * c := Nat.mul_le_mul_left p hc2
          _ = n + k + i := hc.symm
      omega
    · have hd2 : p ∣ L k (n + k) := by
        refine (prime_dvd_L_iff hp).mpr ⟨p - (n + k), by omega, by omega, ?_⟩
        rw [Nat.add_sub_cancel' (by omega)]
        exact Nat.dvd_refl p
      have hd1 : p ∣ L k n := by rwa [← heq]
      rcases (prime_dvd_L_iff hp).mp hd1 with ⟨j, hj1, hjk, ⟨c, hc⟩⟩
      have hc0 : c ≠ 0 := by
        intro hc0; rw [hc0, Nat.mul_zero] at hc; omega
      have hc1 : 1 ≤ c := by omega
      have : p ≤ n + j := by
        calc p = p * 1 := (Nat.mul_one p).symm
          _ ≤ p * c := Nat.mul_le_mul_left p hc1
          _ = n + j := hc.symm
      omega
  · have h2kn : 2 * k ≤ n := Nat.le_of_not_lt hn
    rcases sylvester_schur (k := 2 * k) (n := n) (by omega) h2kn with ⟨p, hp, h2kp, hdvd⟩
    have hcap := adjacent_prime_cap heq hp hdvd
    omega

end Erdos677Core
