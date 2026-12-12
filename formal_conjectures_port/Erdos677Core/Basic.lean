namespace Erdos677Core

/-!
# Core Number Theory, Block LCM, Legendre/Kummer Bounds, and Primorials (Init-Only Lean 4.14.0)

This module builds all elementary number-theoretic foundations from scratch using only
Lean 4.14.0 `Init` (no Mathlib, no `sorry`, no custom `axiom`, no `native_decide`).
-/

/-! ## 0. Tiny `Init` Arithmetic Helpers -/

theorem strongInd {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n :=
  fun n => Nat.strongRecOn n h

theorem le_of_mul_le_mul_right {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  apply Nat.le_of_not_lt
  intro hlt
  have : b * c < a * c := Nat.mul_lt_mul_of_pos_right hlt hc
  omega

theorem div_pos_of_le {a b : Nat} (hba : b ≤ a) (hb : 0 < b) : 0 < a / b := by
  cases h : a / b with
  | zero =>
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a hb
    rw [h, Nat.mul_zero, Nat.zero_add] at h1
    omega
  | succ _ => exact Nat.succ_pos _

theorem dvd_mul_of_dvd_left {a b c : Nat} (h : a ∣ b) : a ∣ b * c :=
  Nat.dvd_trans h (Nat.dvd_mul_right b c)

theorem dvd_mul_of_dvd_right {a b c : Nat} (h : a ∣ c) : a ∣ b * c :=
  Nat.dvd_trans h (Nat.dvd_mul_left c b)

/-- Integer square root via binary search, returning `s` with `s * s ≤ n < (s + 1) * (s + 1)`. -/
def isqrtAux (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 ≥ hi then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then isqrtAux n fuel mid hi
      else isqrtAux n fuel lo mid

def isqrt (n : Nat) : Nat := isqrtAux n (n + 2) 0 (n + 1)

private theorem isqrtAux_spec (n fuel lo hi : Nat)
    (hlo : lo * lo ≤ n) (hhi : n < hi * hi) (hlh : lo < hi) (hfuel : hi - lo ≤ fuel) :
    let s := isqrtAux n fuel lo hi
    s * s ≤ n ∧ n < (s + 1) * (s + 1) := by
  induction fuel generalizing lo hi with
  | zero => omega
  | succ f ih =>
    unfold isqrtAux
    split
    · rename_i hge
      have heq : hi = lo + 1 := by omega
      subst heq
      exact ⟨hlo, hhi⟩
    · rename_i hlt
      let mid := (lo + hi) / 2
      have hmid_lo : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      dsimp only
      by_cases hsq : mid * mid ≤ n
      · rw [if_pos hsq]
        exact ih mid hi hsq hhi hmid_hi (by omega)
      · rw [if_neg hsq]
        exact ih lo mid hlo (Nat.lt_of_not_le hsq) hmid_lo (by omega)

theorem isqrt_sq_le (n : Nat) : isqrt n * isqrt n ≤ n := by
  have h1 : (0 : Nat) * 0 ≤ n := Nat.zero_le n
  have h2 : n < (n + 1) * (n + 1) := by
    have : 1 * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.succ_pos n)
    omega
  exact (isqrtAux_spec n (n + 2) 0 (n + 1) h1 h2 (Nat.succ_pos n) (by omega)).1

theorem lt_succ_isqrt_sq (n : Nat) : n < (isqrt n + 1) * (isqrt n + 1) := by
  have h1 : (0 : Nat) * 0 ≤ n := Nat.zero_le n
  have h2 : n < (n + 1) * (n + 1) := by
    have : 1 * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.succ_pos n)
    omega
  exact (isqrtAux_spec n (n + 2) 0 (n + 1) h1 h2 (Nat.succ_pos n) (by omega)).2

theorem isqrt_mono {a b : Nat} (h : a ≤ b) : isqrt a ≤ isqrt b := by
  apply Nat.le_of_not_lt
  intro hlt
  have h1 : isqrt b + 1 ≤ isqrt a := hlt
  have h2 : (isqrt b + 1) * (isqrt b + 1) ≤ isqrt a * isqrt a := Nat.mul_le_mul h1 h1
  have h3 := isqrt_sq_le a
  have h4 := lt_succ_isqrt_sq b
  omega

theorem isqrt_le_of_lt_sq {n s : Nat} (h : n < (s + 1) * (s + 1)) : isqrt n ≤ s := by
  apply Nat.le_of_not_lt
  intro hlt
  have h1 : s + 1 ≤ isqrt n := hlt
  have h2 : (s + 1) * (s + 1) ≤ isqrt n * isqrt n := Nat.mul_le_mul h1 h1
  have h3 := isqrt_sq_le n
  omega

/-! ## 1. Primality and Divisibility -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1
theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
theorem IsPrime.ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 := Nat.ne_of_gt hp.pos
theorem IsPrime.ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by
  have := hp.1; omega

def hasDivisorFrom (n d : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivisorFrom n (d + 1) fuel

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false else !hasDivisorFrom n 2 n

private theorem hasDivisorFrom_eq_true_iff (n d fuel : Nat) (hd : 2 ≤ d)
    (hfuel : n ≤ d + fuel) :
    hasDivisorFrom n d fuel = true ↔ ∃ k, d ≤ k ∧ k * k ≤ n ∧ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [hasDivisorFrom, Bool.false_eq_true, false_iff]
    intro ⟨k, hdk, hkk, _⟩
    have h1 : 2 * k ≤ k * k := Nat.mul_le_mul_right k (Nat.le_trans hd hdk)
    omega
  | succ f ih =>
    unfold hasDivisorFrom
    split
    · rename_i hgt
      simp only [Bool.false_eq_true, false_iff]
      intro ⟨k, hdk, hkk, _⟩
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · rename_i hle
      have hdd : d * d ≤ n := Nat.le_of_not_lt hle
      split
      · rename_i hmod
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
        exact ⟨fun _ => ⟨d, Nat.le_refl d, hdd, hdvd⟩, fun _ => rfl⟩
      · rename_i hmod
        have hndvd : ¬ d ∣ n := by
          intro h
          have : n % d = 0 := Nat.mod_eq_zero_of_dvd h
          exact hmod (beq_iff_eq.mpr this)
        rw [ih (d + 1) (by omega) (by omega)]
        constructor
        · intro ⟨k, hk1, hk2, hk3⟩
          exact ⟨k, by omega, hk2, hk3⟩
        · intro ⟨k, hk1, hk2, hk3⟩
          have hne : k ≠ d := by intro heq; subst heq; exact hndvd hk3
          exact ⟨k, by omega, hk2, hk3⟩

theorem isPrimeBool_iff (n : Nat) : isPrimeBool n = true ↔ IsPrime n := by
  unfold isPrimeBool
  split
  · rename_i hlt
    simp only [Bool.false_eq_true, false_iff]
    intro hp
    have := hp.1
    omega
  · rename_i hge
    have hn : 2 ≤ n := Nat.le_of_not_lt hge
    rw [Bool.not_eq_true']
    constructor
    · intro hfalse
      refine ⟨hn, fun d hd => ?_⟩
      by_cases hd0 : d = 0
      · subst hd0; rcases hd with ⟨c, hc⟩; simp at hc; omega
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      by_cases hdn : d = n
      · exact Or.inr hdn
      exfalso
      rcases hd with ⟨q, hq⟩
      have hd2 : 2 ≤ d := by omega
      have hq2 : 2 ≤ q := by
        cases q with
        | zero => simp at hq; omega
        | succ q' =>
          cases q' with
          | zero => simp at hq; exact absurd hq.symm hdn
          | succ _ => omega
      have hmin : (d * d ≤ n) ∨ (q * q ≤ n) := by
        by_cases hdq : d ≤ q
        · left; calc d * d ≤ d * q := Nat.mul_le_mul_left d hdq
            _ = n := hq.symm
        · right; calc q * q ≤ d * q := Nat.mul_le_mul_right q (Nat.le_of_not_le hdq)
            _ = n := hq.symm
      have htrue : hasDivisorFrom n 2 n = true := by
        rw [hasDivisorFrom_eq_true_iff n 2 n (Nat.le_refl 2) (by omega)]
        rcases hmin with hdd | hqq
        · exact ⟨d, hd2, hdd, ⟨q, hq⟩⟩
        · exact ⟨q, hq2, hqq, ⟨d, by rw [Nat.mul_comm]; exact hq⟩⟩
      rw [hfalse] at htrue
      exact Bool.noConfusion htrue
    · intro hp
      cases h : hasDivisorFrom n 2 n with
      | false => rfl
      | true =>
        exfalso
        rw [hasDivisorFrom_eq_true_iff n 2 n (Nat.le_refl 2) (by omega)] at h
        rcases h with ⟨k, hk2, hkk, hkd⟩
        rcases hp.2 k hkd with rfl | rfl
        · omega
        · have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
          omega

theorem gcd_mul_right_eq (a b c : Nat) : Nat.gcd (a * c) (b * c) = Nat.gcd a b * c := by
  induction a using strongInd generalizing b with
  | _ a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · rw [Nat.gcd_rec a b, Nat.gcd_rec (a * c) (b * c)]
      have hmod : (b * c) % (a * c) = (b % a) * c := by
        rw [Nat.mul_mod_mul_right]
      rw [hmod]
      exact ih (b % a) (Nat.mod_lt b (Nat.pos_of_ne_zero ha)) a

theorem IsPrime.coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (h : ¬ p ∣ a) :
    Nat.gcd p a = 1 := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | h2
  · exact h1
  · exfalso; apply h; rw [← h2]; exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := hp.coprime_of_not_dvd ha
    have h1 : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right p b) h
    rw [gcd_mul_right_eq, hcop, Nat.one_mul] at h1
    exact h1

theorem IsPrime.dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero] at h
    have := Nat.le_of_dvd (by decide) h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact ih h1
    · exact h2

theorem IsPrime.dvd_lcm {p a b : Nat} (hp : IsPrime p) (h : p ∣ Nat.lcm a b) :
    p ∣ a ∨ p ∣ b := by
  have hlcm : Nat.lcm a b ∣ a * b := Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a)
  exact hp.dvd_mul (Nat.dvd_trans h hlcm)

theorem IsPrime.eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) : p = q := by
  rcases hq.2 p h with h1 | h2
  · exact absurd h1 hp.ne_one
  · exact h2

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  revert hn
  induction n using strongInd with
  | _ n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have hbf : isPrimeBool n = false := by
        cases h : isPrimeBool n with
        | false => rfl
        | true => exact absurd ((isPrimeBool_iff n).mp h) hp
      unfold isPrimeBool at hbf
      have hge : ¬ n < 2 := by omega
      simp only [hge, ↓reduceIte, Bool.not_eq_false'] at hbf
      rw [hasDivisorFrom_eq_true_iff n 2 n (Nat.le_refl 2) (by omega)] at hbf
      rcases hbf with ⟨k, hk2, hkk, hkd⟩
      have hkn : k < n := by
        have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
        omega
      rcases ih k hkn hk2 with ⟨p, hpp, hpk⟩
      exact ⟨p, hpp, Nat.dvd_trans hpk hkd⟩

theorem coprime_dvd_mul_right {a b c : Nat} (hcop : Nat.gcd a b = 1) (hab : a ∣ c) (hbc : b ∣ c) :
    a * b ∣ c := by
  rcases hab with ⟨x, rfl⟩
  have hbx : b ∣ x := by
    have h1 : b ∣ Nat.gcd (b * x) (a * x) := Nat.dvd_gcd (Nat.dvd_mul_right b x) hbc
    rw [gcd_mul_right_eq, Nat.gcd_comm, hcop, Nat.one_mul] at h1
    exact h1
  rcases hbx with ⟨y, rfl⟩
  exact ⟨y, by rw [Nat.mul_assoc]⟩

/-! ## 2. Block LCM `L k n = lcm(n+1, ..., n+k)` -/

def L : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, n => Nat.lcm (L k n) (n + k + 1)

theorem L_zero (n : Nat) : L 0 n = 1 := rfl
theorem L_one (n : Nat) : L 1 n = n + 1 := by
  simp only [L, Nat.lcm, Nat.one_mul, Nat.gcd_one_left, Nat.div_one, Nat.add_zero]

theorem lcm_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < Nat.lcm a b := by
  unfold Nat.lcm
  have hgcd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hle : Nat.gcd a b ≤ a * b :=
    Nat.le_of_dvd (Nat.mul_pos ha hb) (Nat.dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_mul_right a b))
  exact div_pos_of_le hle hgcd

theorem L_pos (k n : Nat) : 0 < L k n := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact lcm_pos ih (Nat.succ_pos _)

theorem dvd_L_of_mem {k n i : Nat} (hi1 : 1 ≤ i) (hik : i ≤ k) : (n + i) ∣ L k n := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [L]
    by_cases h : i ≤ k
    · exact Nat.dvd_trans (ih h) (Nat.dvd_lcm_left _ _)
    · have heq : i = k + 1 := by omega
      subst heq
      rw [← Nat.add_assoc]
      exact Nat.dvd_lcm_right _ _

theorem prime_dvd_L_iff {p k n : Nat} (hp : IsPrime p) :
    p ∣ L k n ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ p ∣ (n + i) := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp only [L] at h
      have := Nat.le_of_dvd (by decide) h
      have := hp.1; omega
    · intro ⟨i, hi1, hi0, _⟩; omega
  | succ k ih =>
    simp only [L]
    constructor
    · intro h
      rcases hp.dvd_lcm h with h1 | h2
      · rcases ih.mp h1 with ⟨i, hi1, hik, hpi⟩
        exact ⟨i, hi1, by omega, hpi⟩
      · exact ⟨k + 1, by omega, Nat.le_refl _, by rw [← Nat.add_assoc]; exact h2⟩
    · intro ⟨i, hi1, hik, hpi⟩
      exact Nat.dvd_trans hpi (dvd_L_of_mem hi1 hik)

theorem lcm_assoc (a b c : Nat) : Nat.lcm (Nat.lcm a b) c = Nat.lcm a (Nat.lcm b c) := by
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd
    · apply Nat.lcm_dvd
      · exact Nat.dvd_lcm_left a _
      · exact Nat.dvd_trans (Nat.dvd_lcm_left b c) (Nat.dvd_lcm_right a _)
    · exact Nat.dvd_trans (Nat.dvd_lcm_right b c) (Nat.dvd_lcm_right a _)
  · apply Nat.lcm_dvd
    · exact Nat.dvd_trans (Nat.dvd_lcm_left a b) (Nat.dvd_lcm_left _ c)
    · apply Nat.lcm_dvd
      · exact Nat.dvd_trans (Nat.dvd_lcm_right a b) (Nat.dvd_lcm_left _ c)
      · exact Nat.dvd_lcm_right _ c

theorem L_add (a b n : Nat) : L (a + b) n = Nat.lcm (L a n) (L b (n + a)) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, L]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_lcm_left _ 1
    · exact Nat.lcm_dvd (Nat.dvd_refl _) (Nat.one_dvd _)
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [L]
    rw [ih, lcm_assoc]
    have h : n + (a + b) + 1 = (n + a) + b + 1 := by omega
    rw [h]

theorem L_two_mul (k n : Nat) : L (2 * k) n = Nat.lcm (L k n) (L k (n + k)) := by
  have h : 2 * k = k + k := by omega
  rw [h, L_add]

theorem lcm_le_mul (a b : Nat) : Nat.lcm a b ≤ a * b := by
  unfold Nat.lcm
  exact Nat.div_le_self (a * b) (Nat.gcd a b)

theorem L_le_pow (k n : Nat) : L k n ≤ (n + k) ^ k := by
  induction k with
  | zero => simp [L]
  | succ k ih =>
    simp only [L, Nat.pow_succ]
    calc Nat.lcm (L k n) (n + k + 1)
        ≤ L k n * (n + k + 1) := lcm_le_mul _ _
      _ ≤ (n + k) ^ k * (n + k + 1) := Nat.mul_le_mul_right _ ih
      _ ≤ (n + (k + 1)) ^ k * (n + (k + 1)) := by
        apply Nat.mul_le_mul
        · exact Nat.pow_le_pow_left (by omega) k
        · omega

/-! ## 3. Factorials and Binomial Coefficients -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_mul_fact_mul_fact {n k : Nat} (h : k ≤ n) :
    choose n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero => simp [choose, fact]
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · have : k = n := by omega
        subst this
        simp [choose_self, fact]
      · have hle1 : k ≤ n := by omega
        have hle2 : k + 1 ≤ n := by omega
        have h1 := ih hle1
        have h2 := ih hle2
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        simp only [choose, hsub1]
        rw [Nat.add_mul, Nat.add_mul]
        have t1 : choose n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
          change choose n k * ((k + 1) * fact k) * fact (n - k) = (k + 1) * fact n
          calc choose n k * ((k + 1) * fact k) * fact (n - k)
              = (k + 1) * (choose n k * fact k * fact (n - k)) := by
                rw [Nat.mul_left_comm (choose n k), Nat.mul_assoc (k + 1)]
            _ = (k + 1) * fact n := by rw [h1]
        have t2 : choose n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
          have hf : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            conv => lhs; rw [hsub2]
            rw [fact, ← hsub2]
          rw [hf]
          calc choose n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1)))
              = (n - k) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by
                rw [Nat.mul_left_comm]
            _ = (n - k) * fact n := by rw [h2]
        rw [t1, t2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  have heq := choose_mul_fact_mul_fact h
  have hfp := fact_pos n
  cases hc : choose n k with
  | zero => rw [hc, Nat.zero_mul, Nat.zero_mul] at heq; omega
  | succ _ => exact Nat.succ_pos _

theorem choose_symm {n k : Nat} (h : k ≤ n) : choose n (n - k) = choose n k := by
  have h1 := choose_mul_fact_mul_fact h
  have h2 := choose_mul_fact_mul_fact (show n - k ≤ n by omega)
  have hsub : n - (n - k) = k := by omega
  rw [hsub] at h2
  have h3 : choose n (n - k) * (fact k * fact (n - k)) = choose n k * (fact k * fact (n - k)) := by
    calc choose n (n - k) * (fact k * fact (n - k))
        = choose n (n - k) * fact (n - k) * fact k := by
          rw [Nat.mul_comm (fact k), ← Nat.mul_assoc]
      _ = fact n := h2
      _ = choose n k * fact k * fact (n - k) := h1.symm
      _ = choose n k * (fact k * fact (n - k)) := Nat.mul_assoc _ _ _
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos k) (fact_pos (n - k))) h3

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_le_of_le {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_le_mul {f : Nat → Nat} {n B : Nat} (h : ∀ i, i < n → f i ≤ B) :
    sumRange f n ≤ n * B := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem le_sumRange_of_mem {f : Nat → Nat} {n i : Nat} (hi : i < n) :
    f i ≤ sumRange f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases h : i < n
    · exact Nat.le_trans (ih h) (Nat.le_add_right _ _)
    · have : i = n := by omega
      subst this
      exact Nat.le_add_left _ _

theorem sum_choose_eq_two_pow (n : Nat) :
    sumRange (fun k => choose n k) (n + 1) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsplit : sumRange (fun k => choose (n + 1) k) (n + 2) =
        1 + sumRange (fun k => choose (n + 1) (k + 1)) (n + 1) := by
      clear ih
      suffices ∀ m, sumRange (fun k => choose (n + 1) k) (m + 1) =
          1 + sumRange (fun k => choose (n + 1) (k + 1)) m from this (n + 1)
      intro m
      induction m with
      | zero => simp [sumRange, choose]
      | succ m ihm =>
        change sumRange (fun k => choose (n + 1) k) (m + 1) + choose (n + 1) (m + 1) =
               1 + (sumRange (fun k => choose (n + 1) (k + 1)) m + choose (n + 1) (m + 1))
        rw [ihm, Nat.add_assoc]
    rw [hsplit]
    have hstep : sumRange (fun k => choose (n + 1) (k + 1)) (n + 1) =
        sumRange (fun k => choose n k) (n + 1) +
        sumRange (fun k => choose n (k + 1)) (n + 1) := by
      rw [← sumRange_add]
      exact sumRange_congr (fun k _ => rfl)
    rw [hstep, ih]
    have hshift : 1 + sumRange (fun k => choose n (k + 1)) (n + 1) =
        sumRange (fun k => choose n k) (n + 1) + choose n (n + 1) := by
      clear ih hsplit hstep
      suffices ∀ m, 1 + sumRange (fun k => choose n (k + 1)) m =
          sumRange (fun k => choose n k) m + choose n m by
        simpa [sumRange] using this (n + 1)
      intro m
      induction m with
      | zero => simp [sumRange, choose_zero_right]
      | succ m ihm =>
        simp only [sumRange]
        omega
    have hzero : choose n (n + 1) = 0 := choose_eq_zero_of_lt (Nat.lt_succ_self n)
    rw [Nat.pow_succ]
    omega

theorem choose_le_two_pow (n k : Nat) : choose n k ≤ 2 ^ n := by
  by_cases h : k ≤ n
  · rw [← sum_choose_eq_two_pow n]
    exact le_sumRange_of_mem (by omega)
  · rw [choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

theorem two_pow_two_mul (m : Nat) : 2 ^ (2 * m) = 4 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h1, Nat.pow_succ, Nat.pow_succ, ih, Nat.pow_succ]
    omega

theorem choose_two_mul_add_one_le (m : Nat) : choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsum := sum_choose_eq_two_pow (2 * m + 1)
  have h1 : choose (2 * m + 1) m + choose (2 * m + 1) (m + 1) ≤ 2 ^ (2 * m + 1) := by
    rw [← hsum]
    have hsplit : ∀ r, m + 1 < r →
        choose (2 * m + 1) m + choose (2 * m + 1) (m + 1) ≤
        sumRange (fun k => choose (2 * m + 1) k) r := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ihr =>
        simp only [sumRange]
        by_cases h : m + 1 < r
        · exact Nat.le_trans (ihr h) (Nat.le_add_right _ _)
        · have heq : r = m + 1 := by omega
          subst heq
          have hm : choose (2 * m + 1) m ≤ sumRange (fun k => choose (2 * m + 1) k) (m + 1) :=
            le_sumRange_of_mem (Nat.lt_succ_self m)
          exact Nat.add_le_add_right hm _
    exact hsplit (2 * m + 2) (by omega)
  have hsym : choose (2 * m + 1) (m + 1) = choose (2 * m + 1) m := by
    have := choose_symm (n := 2 * m + 1) (k := m) (by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at this
    exact this
  rw [hsym] at h1
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [Nat.pow_succ, two_pow_two_mul, Nat.mul_comm]
  rw [hpow] at h1
  omega

theorem choose_le_central (n k : Nat) : choose (2 * n) k ≤ choose (2 * n) n := by
  have hmono : ∀ a, a < n → choose (2 * n) a ≤ choose (2 * n) (a + 1) := by
    intro a ha
    have h1 := choose_mul_fact_mul_fact (n := 2 * n) (k := a) (by omega)
    have h2 := choose_mul_fact_mul_fact (n := 2 * n) (k := a + 1) (by omega)
    have hsub : 2 * n - a = (2 * n - (a + 1)) + 1 := by omega
    have hmul : choose (2 * n) a * (2 * n - a) = choose (2 * n) (a + 1) * (a + 1) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos a) (fact_pos (2 * n - (a + 1))))
      have hlhs : choose (2 * n) a * (2 * n - a) * (fact a * fact (2 * n - (a + 1))) = fact (2 * n) := by
        have hf : fact (2 * n - a) = (2 * n - a) * fact (2 * n - (a + 1)) := by
          conv => lhs; rw [hsub]
          rw [fact, ← hsub]
        calc choose (2 * n) a * (2 * n - a) * (fact a * fact (2 * n - (a + 1)))
            = choose (2 * n) a * fact a * ((2 * n - a) * fact (2 * n - (a + 1))) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (2 * n - a), ← Nat.mul_assoc]
          _ = choose (2 * n) a * fact a * fact (2 * n - a) := by rw [← hf]
          _ = fact (2 * n) := h1
      have hrhs : choose (2 * n) (a + 1) * (a + 1) * (fact a * fact (2 * n - (a + 1))) = fact (2 * n) := by
        calc choose (2 * n) (a + 1) * (a + 1) * (fact a * fact (2 * n - (a + 1)))
            = choose (2 * n) (a + 1) * ((a + 1) * fact a) * fact (2 * n - (a + 1)) := by
              rw [Nat.mul_assoc, ← Nat.mul_assoc (a + 1), ← Nat.mul_assoc]
          _ = choose (2 * n) (a + 1) * fact (a + 1) * fact (2 * n - (a + 1)) := rfl
          _ = fact (2 * n) := h2
      rw [hlhs, hrhs]
    have hle : a + 1 ≤ 2 * n - a := by omega
    have hle2 : choose (2 * n) a * (a + 1) ≤ choose (2 * n) (a + 1) * (a + 1) := by
      rw [← hmul]
      exact Nat.mul_le_mul_left _ hle
    exact le_of_mul_le_mul_right hle2 (Nat.succ_pos a)
  have hinc : ∀ d a, a + d = n → choose (2 * n) a ≤ choose (2 * n) n := by
    intro d
    induction d with
    | zero =>
      intro a ha
      have : a = n := by omega
      subst this
      exact Nat.le_refl _
    | succ d ih =>
      intro a ha
      exact Nat.le_trans (hmono a (by omega)) (ih (a + 1) (by omega))
  by_cases hk : k ≤ 2 * n
  · by_cases hkn : k ≤ n
    · exact hinc (n - k) k (by omega)
    · rw [← choose_symm hk]
      exact hinc (n - (2 * n - k)) (2 * n - k) (by omega)
  · rw [choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

theorem four_pow_le_choose_two_mul (n : Nat) : 4 ^ n ≤ (2 * n + 1) * choose (2 * n) n := by
  rw [← two_pow_two_mul n, ← sum_choose_eq_two_pow (2 * n)]
  exact sumRange_le_mul (fun k _ => choose_le_central n k)

/-- Rising product `∏_{i=1}^k (m + i)`. -/
def risingProd (m : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => risingProd m k * (m + k + 1)

theorem risingProd_mul_fact (m k : Nat) : risingProd m k * fact m = fact (m + k) := by
  induction k with
  | zero => simp [risingProd]
  | succ k ih =>
    simp only [risingProd, ← Nat.add_assoc, fact]
    calc risingProd m k * (m + k + 1) * fact m
        = (m + k + 1) * (risingProd m k * fact m) := by
          rw [Nat.mul_right_comm, Nat.mul_comm _ (m + k + 1)]
      _ = (m + k + 1) * fact (m + k) := by rw [ih]

theorem risingProd_eq_choose_mul_fact (m k : Nat) :
    risingProd m k = choose (m + k) k * fact k := by
  have h := choose_mul_fact_mul_fact (n := m + k) (k := k) (by omega)
  have hsub : m + k - k = m := by omega
  rw [hsub] at h
  exact Nat.eq_of_mul_eq_mul_right (fact_pos m) (by rw [risingProd_mul_fact, h])

/-- Elementary binomial lower bound: `(m + k)^k ≤ k^k * choose (m + k) k`. -/
theorem pow_le_pow_mul_choose (m k : Nat) : (m + k) ^ k ≤ k ^ k * choose (m + k) k := by
  suffices h : (m + k) ^ k * fact k ≤ k ^ k * risingProd m k by
    rw [risingProd_eq_choose_mul_fact, ← Nat.mul_assoc] at h
    exact le_of_mul_le_mul_right h (fact_pos k)
  suffices hgen : ∀ j, j ≤ k → (m + k) ^ j * fact j ≤ k ^ j * risingProd m j from
    hgen k (Nat.le_refl k)
  intro j hj
  induction j with
  | zero => simp [fact, risingProd]
  | succ j ih =>
    have hstep : (m + k) * (j + 1) ≤ k * (m + j + 1) := by
      have : m * (j + 1) ≤ m * k := Nat.mul_le_mul_left m hj
      have h1 : (m + k) * (j + 1) = m * (j + 1) + k * (j + 1) := Nat.add_mul m k (j + 1)
      have h2 : k * (m + j + 1) = k * m + k * (j + 1) := by
        rw [Nat.add_assoc, Nat.mul_add]
      rw [h1, h2, Nat.mul_comm k m]
      exact Nat.add_le_add_right this _
    have hih := ih (by omega)
    have hlhs : (m + k) ^ (j + 1) * fact (j + 1) =
        ((m + k) ^ j * fact j) * ((m + k) * (j + 1)) := by
      simp only [Nat.pow_succ, fact]
      rw [Nat.mul_assoc ((m + k) ^ j), Nat.mul_comm (j + 1) (fact j),
          ← Nat.mul_assoc (m + k), Nat.mul_comm (m + k) (fact j),
          Nat.mul_assoc (fact j), ← Nat.mul_assoc ((m + k) ^ j)]
    have hrhs : (k ^ j * risingProd m j) * (k * (m + j + 1)) =
        k ^ (j + 1) * risingProd m (j + 1) := by
      simp only [Nat.pow_succ, risingProd]
      rw [Nat.mul_assoc (k ^ j), Nat.mul_left_comm (risingProd m j) k,
          ← Nat.mul_assoc (k ^ j)]
    rw [hlhs, ← hrhs]
    exact Nat.mul_le_mul hih hstep

/-- Ratio lower bound: for `n ≥ k`, `(n + k)^k * choose (2*k) k ≤ (2*k)^k * choose (n + k) k`. -/
theorem choose_ratio_lower {n k : Nat} (hnk : k ≤ n) :
    (n + k) ^ k * choose (2 * k) k ≤ (2 * k) ^ k * choose (n + k) k := by
  suffices h : (n + k) ^ k * risingProd k k ≤ (2 * k) ^ k * risingProd n k by
    rw [risingProd_eq_choose_mul_fact k k, risingProd_eq_choose_mul_fact n k] at h
    have h2k : k + k = 2 * k := by omega
    rw [h2k] at h
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h
    exact le_of_mul_le_mul_right h (fact_pos k)
  suffices hgen : ∀ j, j ≤ k → (n + k) ^ j * risingProd k j ≤ (2 * k) ^ j * risingProd n j from
    hgen k (Nat.le_refl k)
  intro j hj
  induction j with
  | zero => simp [risingProd]
  | succ j ih =>
    have hstep : (n + k) * (k + j + 1) ≤ (2 * k) * (n + j + 1) := by
      have h1 : (n + k) * (k + j + 1) = n * k + n * (j + 1) + k * k + k * (j + 1) := by
        rw [Nat.add_assoc k j 1, Nat.mul_add, Nat.add_mul, Nat.add_mul]
        omega
      have h2 : (2 * k) * (n + j + 1) = n * k + n * k + k * (j + 1) + k * (j + 1) := by
        rw [Nat.add_assoc n j 1, Nat.mul_add, Nat.two_mul, Nat.add_mul, Nat.add_mul, Nat.mul_comm k n]
        omega
      have hdiff : k * k + n * (j + 1) ≤ n * k + k * (j + 1) := by
        have hmul : (k - (j + 1)) * k ≤ (k - (j + 1)) * n := Nat.mul_le_mul_left _ hnk
        have ha : (k - (j + 1)) * k + (j + 1) * k = k * k := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hj]
        have hb : (k - (j + 1)) * n + (j + 1) * n = k * n := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hj]
        have hc : k * n = n * k := Nat.mul_comm k n
        have hd : (j + 1) * k = k * (j + 1) := Nat.mul_comm _ _
        have he : (j + 1) * n = n * (j + 1) := Nat.mul_comm _ _
        omega
      omega
    have hih := ih (by omega)
    have hlhs : (n + k) ^ (j + 1) * risingProd k (j + 1) =
        ((n + k) ^ j * risingProd k j) * ((n + k) * (k + j + 1)) := by
      simp only [Nat.pow_succ, risingProd]
      rw [Nat.mul_assoc ((n + k) ^ j), Nat.mul_left_comm (n + k) (risingProd k j),
          ← Nat.mul_assoc ((n + k) ^ j)]
    have hrhs : ((2 * k) ^ j * risingProd n j) * ((2 * k) * (n + j + 1)) =
        (2 * k) ^ (j + 1) * risingProd n (j + 1) := by
      simp only [Nat.pow_succ, risingProd]
      rw [Nat.mul_assoc ((2 * k) ^ j), Nat.mul_left_comm (risingProd n j) (2 * k),
          ← Nat.mul_assoc ((2 * k) ^ j)]
    rw [hlhs, ← hrhs]
    exact Nat.mul_le_mul hih hstep

/-- Combined lower bound for `n ≥ k`: `(2 * (n + k))^k ≤ (2*k + 1) * k^k * choose (n + k) k`. -/
theorem two_mul_pow_le_choose {n k : Nat} (hnk : k ≤ n) :
    (2 * (n + k)) ^ k ≤ (2 * k + 1) * k ^ k * choose (n + k) k := by
  have h1 := four_pow_le_choose_two_mul k
  have h2 := choose_ratio_lower hnk
  have h3 : (n + k) ^ k * 4 ^ k ≤ (2 * k + 1) * (2 * k) ^ k * choose (n + k) k := by
    calc (n + k) ^ k * 4 ^ k
        ≤ (n + k) ^ k * ((2 * k + 1) * choose (2 * k) k) := Nat.mul_le_mul_left _ h1
      _ = (2 * k + 1) * ((n + k) ^ k * choose (2 * k) k) := by rw [Nat.mul_left_comm]
      _ ≤ (2 * k + 1) * ((2 * k) ^ k * choose (n + k) k) := Nat.mul_le_mul_left _ h2
      _ = (2 * k + 1) * (2 * k) ^ k * choose (n + k) k := by rw [Nat.mul_assoc]
  have hlhs : (n + k) ^ k * 4 ^ k = (2 * (n + k)) ^ k * 2 ^ k := by
    rw [Nat.mul_pow, show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow,
        Nat.mul_comm (2 ^ k) ((n + k) ^ k), Nat.mul_assoc]
  have hrhs : (2 * k + 1) * (2 * k) ^ k * choose (n + k) k =
      ((2 * k + 1) * k ^ k * choose (n + k) k) * 2 ^ k := by
    rw [Nat.mul_pow, Nat.mul_left_comm (2 * k + 1), Nat.mul_assoc (2 ^ k),
        Nat.mul_comm (2 ^ k), Nat.mul_assoc (2 * k + 1)]
  rw [hlhs, hrhs] at h3
  exact le_of_mul_le_mul_right h3 (Nat.pow_pos (by decide))

theorem prime_dvd_risingProd_iff {p m k : Nat} (hp : IsPrime p) :
    p ∣ risingProd m k ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ p ∣ (m + i) := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp only [risingProd] at h
      have := Nat.le_of_dvd (by decide) h
      have := hp.1; omega
    · intro ⟨i, hi1, hi0, _⟩; omega
  | succ k ih =>
    simp only [risingProd]
    constructor
    · intro h
      rcases hp.dvd_mul h with h1 | h2
      · rcases ih.mp h1 with ⟨i, hi1, hik, hpi⟩
        exact ⟨i, hi1, by omega, hpi⟩
      · exact ⟨k + 1, by omega, Nat.le_refl _, by rw [← Nat.add_assoc]; exact h2⟩
    · intro ⟨i, hi1, hik, hpi⟩
      by_cases h : i ≤ k
      · exact dvd_mul_of_dvd_left (ih.mpr ⟨i, hi1, h, hpi⟩)
      · have heq : i = k + 1 := by omega
        subst heq
        have hpi' : p ∣ m + k + 1 := by rw [Nat.add_assoc]; exact hpi
        exact dvd_mul_of_dvd_right hpi'

theorem prime_dvd_choose_imp_dvd_L {p m k : Nat} (hp : IsPrime p) (h : p ∣ choose (m + k) k) :
    p ∣ L k m := by
  have hdvd : p ∣ risingProd m k := by
    rw [risingProd_eq_choose_mul_fact]
    exact dvd_mul_of_dvd_left h
  rw [prime_dvd_L_iff hp]
  exact (prime_dvd_risingProd_iff hp).mp hdvd

/-! ## 4. p-adic Valuation, Legendre's Formula, and Kummer's Bound -/

def vpAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if 2 ≤ p ∧ 0 < n ∧ n % p = 0 then 1 + vpAux p fuel (n / p) else 0

def vp (p n : Nat) : Nat := vpAux p n n

private theorem vpAux_eq_of_le (p n f1 f2 : Nat) (hf1 : n ≤ f1) (hf2 : n ≤ f2) :
    vpAux p f1 n = vpAux p f2 n := by
  induction f1 generalizing n f2 with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    cases f2 <;> simp [vpAux]
  | succ f1 ih =>
    cases f2 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn; simp [vpAux]
    | succ f2 =>
      simp only [vpAux]
      split
      · rename_i h
        have hlt : n / p < n := Nat.div_lt_self h.2.1 (by omega)
        congr 1
        exact ih (n / p) f2 (by omega) (by omega)
      · rfl

theorem vp_eq_zero_of_not_dvd {p n : Nat} (h : ¬ p ∣ n) : vp p n = 0 := by
  unfold vp
  cases n with
  | zero => simp [vpAux]
  | succ n =>
    simp only [vpAux]
    split
    · rename_i hc
      exact absurd (Nat.dvd_of_mod_eq_zero hc.2.2) h
    · rfl

theorem vp_zero (p : Nat) : vp p 0 = 0 := rfl

theorem vp_mul_prime {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    vp p (p * n) = 1 + vp p n := by
  have hlt : n < p * n := by
    have : 1 * n < p * n := Nat.mul_lt_mul_of_pos_right (by omega) hn
    simpa using this
  unfold vp
  cases hpn : p * n with
  | zero => omega
  | succ m =>
    simp only [vpAux]
    have hdiv : (m + 1) / p = n := by
      rw [← hpn, Nat.mul_div_cancel_left n (by omega)]
    have hmod : (m + 1) % p = 0 := by
      rw [← hpn, Nat.mul_mod_right]
    have hcond : 2 ≤ p ∧ 0 < m + 1 ∧ (m + 1) % p = 0 := ⟨hp, Nat.succ_pos m, hmod⟩
    rw [if_pos hcond, hdiv]
    congr 1
    exact vpAux_eq_of_le p n m n (by omega) (Nat.le_refl n)

theorem pow_vp_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) : p ^ vp p n ∣ n := by
  revert hn
  induction n using strongInd with
  | _ n ih =>
    intro hn
    by_cases hd : p ∣ n
    · rcases hd with ⟨q, hq⟩
      have hqpos : 0 < q := by
        cases q with
        | zero => simp at hq; omega
        | succ _ => exact Nat.succ_pos _
      have hqn : q < n := by
        have : 1 * q < p * q := Nat.mul_lt_mul_of_pos_right (by omega) hqpos
        omega
      rw [hq, vp_mul_prime hp hqpos, Nat.add_comm, Nat.pow_succ, Nat.mul_comm _ p]
      exact Nat.mul_dvd_mul_left p (ih q hqn hqpos)
    · rw [vp_eq_zero_of_not_dvd hd, Nat.pow_zero]
      exact Nat.one_dvd n

theorem not_pow_vp_succ_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    ¬ (p ^ (vp p n + 1) ∣ n) := by
  revert hn
  induction n using strongInd with
  | _ n ih =>
    intro hn
    by_cases hd : p ∣ n
    · rcases hd with ⟨q, hq⟩
      have hqpos : 0 < q := by
        cases q with
        | zero => simp at hq; omega
        | succ _ => exact Nat.succ_pos _
      have hqn : q < n := by
        have : 1 * q < p * q := Nat.mul_lt_mul_of_pos_right (by omega) hqpos
        omega
      rw [hq, vp_mul_prime hp hqpos]
      intro hdiv
      have h1 : p ^ (1 + vp p q + 1) = p * p ^ (vp p q + 1) := by
        rw [Nat.add_comm 1 (vp p q), Nat.pow_succ, Nat.mul_comm]
      rw [h1] at hdiv
      have h2 : p ^ (vp p q + 1) ∣ q := Nat.dvd_of_mul_dvd_mul_left (by omega) hdiv
      exact ih q hqn hqpos h2
    · rw [vp_eq_zero_of_not_dvd hd]
      simpa using hd

theorem dvd_pow_iff_le_vp {p n k : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    p ^ k ∣ n ↔ k ≤ vp p n := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hgt
    have hle : vp p n + 1 ≤ k := hgt
    have hpow : p ^ (vp p n + 1) ∣ p ^ k := by
      rcases Nat.exists_eq_add_of_le hle with ⟨d, rfl⟩
      exact ⟨p ^ d, Nat.pow_add p (vp p n + 1) d⟩
    exact not_pow_vp_succ_dvd hp hn (Nat.dvd_trans hpow h)
  · intro h
    rcases Nat.exists_eq_add_of_le h with ⟨d, hd⟩
    have hpow : p ^ k ∣ p ^ vp p n := ⟨p ^ d, by rw [hd, Nat.pow_add]⟩
    exact Nat.dvd_trans hpow (pow_vp_dvd hp hn)

theorem vp_mul {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    vp p (a * b) = vp p a + vp p b := by
  revert ha
  induction a using strongInd with
  | _ a ih =>
    intro ha
    by_cases hpa : p ∣ a
    · rcases hpa with ⟨q, hq⟩
      have hqpos : 0 < q := by
        cases q with
        | zero => simp at hq; omega
        | succ _ => exact Nat.succ_pos _
      have hqa : q < a := by
        have : 1 * q < p * q := Nat.mul_lt_mul_of_pos_right (by have := hp.1; omega) hqpos
        omega
      rw [hq, Nat.mul_assoc, vp_mul_prime hp.1 (Nat.mul_pos hqpos hb),
          vp_mul_prime hp.1 hqpos, ih q hqa hqpos, Nat.add_assoc]
    · rw [vp_eq_zero_of_not_dvd hpa, Nat.zero_add]
      have hcop : ∀ k x, p ^ k ∣ a * x ↔ p ^ k ∣ x := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ihk =>
          intro x
          constructor
          · intro hk
            rw [Nat.pow_succ] at hk
            have hpx : p ∣ x := by
              have h1 : p ∣ a * x := Nat.dvd_trans (Nat.dvd_mul_left p _) hk
              exact (hp.dvd_mul h1).resolve_left hpa
            rcases hpx with ⟨x', rfl⟩
            have h2 : p ^ k ∣ a * x' := by
              rw [Nat.mul_comm p x', ← Nat.mul_assoc] at hk
              exact Nat.dvd_of_mul_dvd_mul_right hp.pos hk
            have h3 : p ^ k ∣ x' := (ihk x').mp h2
            rw [Nat.pow_succ, Nat.mul_comm p x']
            exact Nat.mul_dvd_mul_right h3 p
          · intro hk
            exact dvd_mul_of_dvd_right hk
      apply Nat.le_antisymm
      · exact (dvd_pow_iff_le_vp hp.1 hb).mp ((hcop _ b).mp (pow_vp_dvd hp.1 (Nat.mul_pos ha hb)))
      · exact (dvd_pow_iff_le_vp hp.1 (Nat.mul_pos ha hb)).mp ((hcop _ b).mpr (pow_vp_dvd hp.1 hb))

private theorem lt_two_pow (m : Nat) : m < 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ihm => rw [Nat.pow_succ]; omega

private theorem div_succ_eq_add_ite (n d : Nat) (hd : 0 < d) :
    (n + 1) / d = n / d + (if d ∣ (n + 1) then 1 else 0) := by
  by_cases h : d ∣ (n + 1)
  · rw [if_pos h]
    rcases h with ⟨q, hq⟩
    have hqpos : 0 < q := by cases q <;> simp_all
    have h1 : (n + 1) / d = q := by rw [hq, Nat.mul_div_cancel_left q hd]
    have h2 : n / d = q - 1 := by
      have hn : n = d * (q - 1) + (d - 1) := by
        have : d * q = d * (q - 1) + d := by
          cases q with
          | zero => omega
          | succ q => simp [Nat.mul_succ]
        omega
      conv => lhs; rw [hn]
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    omega
  · rw [if_neg h, Nat.add_zero]
    have hmod : (n + 1) % d ≠ 0 := fun hm => h (Nat.dvd_of_mod_eq_zero hm)
    have hlt : n % d + 1 < d := by
      have h1 : n % d < d := Nat.mod_lt n hd
      apply Nat.lt_of_not_le
      intro hge
      have heq : n % d + 1 = d := by omega
      have h2 : (n + 1) % d = 0 := by
        have := Nat.div_add_mod n d
        have h3 : n + 1 = d * (n / d + 1) := by rw [Nat.mul_succ]; omega
        rw [h3, Nat.mul_mod_right]
      exact hmod h2
    have hdiv : n + 1 = d * (n / d) + (n % d + 1) := by
      have := Nat.div_add_mod n d; omega
    conv => lhs; rw [hdiv]
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, Nat.add_zero]

/-- Legendre's formula: `vp p (fact n) = ∑_{j=0}^{n-1} n / p^(j+1)`. -/
theorem vp_fact {p : Nat} (hp : IsPrime p) (n : Nat) :
    vp p (fact n) = sumRange (fun j => n / p ^ (j + 1)) n := by
  induction n with
  | zero =>
    simp [fact, sumRange, vp_eq_zero_of_not_dvd (show ¬ p ∣ 1 by
      intro h; have := Nat.le_of_dvd (by decide) h; have := hp.1; omega)]
  | succ n ih =>
    simp only [fact]
    rw [vp_mul hp (Nat.succ_pos n) (fact_pos n), ih]
    have hpow_gt : n < p ^ (n + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self n) (lt_two_pow (n + 1)))
        (Nat.pow_le_pow_left hp.1 (n + 1))
    have hlast : n / p ^ (n + 1) = 0 := Nat.div_eq_of_lt hpow_gt
    have hext : sumRange (fun j => n / p ^ (j + 1)) n =
        sumRange (fun j => n / p ^ (j + 1)) (n + 1) := by
      simp [sumRange, hlast]
    rw [hext]
    have hsum_eq : sumRange (fun j => (n + 1) / p ^ (j + 1)) (n + 1) =
        sumRange (fun j => n / p ^ (j + 1)) (n + 1) +
        sumRange (fun j => if p ^ (j + 1) ∣ (n + 1) then 1 else 0) (n + 1) := by
      rw [← sumRange_add]
      exact sumRange_congr (fun j _ => div_succ_eq_add_ite n _ (Nat.pow_pos hp.pos))
    rw [hsum_eq, Nat.add_comm]
    congr 1
    have hvp_le : vp p (n + 1) ≤ n + 1 := by
      have hpow : p ^ vp p (n + 1) ≤ n + 1 :=
        Nat.le_of_dvd (Nat.succ_pos n) (pow_vp_dvd hp.1 (Nat.succ_pos n))
      have hlt : vp p (n + 1) < p ^ vp p (n + 1) :=
        Nat.lt_of_lt_of_le (lt_two_pow _) (Nat.pow_le_pow_left hp.1 _)
      omega
    have hcount : ∀ m, sumRange (fun j => if j + 1 ≤ vp p (n + 1) then 1 else 0) m =
        min m (vp p (n + 1)) := by
      intro m
      induction m with
      | zero => simp [sumRange]
      | succ m ihm =>
        simp only [sumRange, ihm]
        split <;> omega
    have hcongr : sumRange (fun j => if p ^ (j + 1) ∣ (n + 1) then 1 else 0) (n + 1) =
        sumRange (fun j => if j + 1 ≤ vp p (n + 1) then 1 else 0) (n + 1) := by
      apply sumRange_congr
      intro j _
      by_cases hd : p ^ (j + 1) ∣ (n + 1)
      · rw [if_pos hd, if_pos ((dvd_pow_iff_le_vp hp.1 (Nat.succ_pos n)).mp hd)]
      · rw [if_neg hd, if_neg (fun h => hd ((dvd_pow_iff_le_vp hp.1 (Nat.succ_pos n)).mpr h))]
    rw [hcongr, hcount (n + 1), Nat.min_eq_right hvp_le]

private theorem sumRange_div_pad {p : Nat} (hp : IsPrime p) {a N : Nat} (ha : a ≤ N) :
    sumRange (fun j => a / p ^ (j + 1)) a = sumRange (fun j => a / p ^ (j + 1)) N := by
  induction N with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ N' ih =>
    by_cases h : a ≤ N'
    · simp only [sumRange]
      have hlt : a < p ^ (N' + 1) :=
        Nat.lt_of_le_of_lt h
          (Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self N') (lt_two_pow (N' + 1)))
            (Nat.pow_le_pow_left hp.1 (N' + 1)))
      rw [Nat.div_eq_of_lt hlt, Nat.add_zero]
      exact ih h
    · have : a = N' + 1 := by omega
      subst this; rfl

/-- Kummer's / Legendre's bound: for prime `p` and `k ≤ n`, `p ^ vp p (choose n k) ≤ n` (for `n ≥ 1`). -/
theorem pow_vp_choose_le {p n k : Nat} (hp : IsPrime p) (hn : 1 ≤ n) (hkn : k ≤ n) :
    p ^ vp p (choose n k) ≤ n := by
  have heq := choose_mul_fact_mul_fact hkn
  have hvp_eq : vp p (choose n k) + vp p (fact k) + vp p (fact (n - k)) = vp p (fact n) := by
    rw [← vp_mul hp (choose_pos hkn) (fact_pos k),
        ← vp_mul hp (Nat.mul_pos (choose_pos hkn) (fact_pos k)) (fact_pos (n - k)), heq]
  rw [vp_fact hp n, vp_fact hp k, vp_fact hp (n - k),
      sumRange_div_pad hp hkn, sumRange_div_pad hp (Nat.sub_le n k)] at hvp_eq
  have hterm : ∀ j, n / p ^ (j + 1) ≤
      k / p ^ (j + 1) + (n - k) / p ^ (j + 1) + (if p ^ (j + 1) ≤ n then 1 else 0) := by
    intro j
    let d := p ^ (j + 1)
    have hd : 0 < d := Nat.pow_pos hp.pos
    by_cases hdn : d ≤ n
    · rw [if_pos hdn]
      have h1 := Nat.div_add_mod k d
      have h2 := Nat.div_add_mod (n - k) d
      have h3 : k % d < d := Nat.mod_lt k hd
      have h4 : (n - k) % d < d := Nat.mod_lt (n - k) hd
      have h5 : n < d * (k / d + (n - k) / d + 2) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_two]; omega
      have h6 : n / d < k / d + (n - k) / d + 2 := Nat.div_lt_of_lt_mul h5
      exact Nat.le_of_lt_succ h6
    · rw [if_neg hdn, Nat.add_zero]
      rw [Nat.div_eq_of_lt (Nat.lt_of_not_le hdn)]
      exact Nat.zero_le _
  have hsum_le : sumRange (fun j => n / p ^ (j + 1)) n ≤
      sumRange (fun j => k / p ^ (j + 1)) n +
      sumRange (fun j => (n - k) / p ^ (j + 1)) n +
      sumRange (fun j => if p ^ (j + 1) ≤ n then 1 else 0) n := by
    rw [← sumRange_add, ← sumRange_add]
    exact sumRange_le_of_le (fun j _ => hterm j)
  have hvp_le : vp p (choose n k) ≤ sumRange (fun j => if p ^ (j + 1) ≤ n then 1 else 0) n := by
    omega
  suffices hcount : ∀ m, p ^ sumRange (fun j => if p ^ (j + 1) ≤ n then 1 else 0) m ≤ n by
    exact Nat.le_trans (Nat.pow_le_pow_right hp.pos hvp_le) (hcount n)
  intro m
  induction m with
  | zero => simpa [sumRange] using hn
  | succ m ihm =>
    simp only [sumRange]
    split
    · rename_i hle
      have hsum_le_m : sumRange (fun j => if p ^ (j + 1) ≤ n then 1 else 0) m ≤ m := by
        have := sumRange_le_mul (f := fun j => if p ^ (j + 1) ≤ n then 1 else 0) (n := m) (B := 1)
          (fun j _ => by (try dsimp only); split <;> omega)
        simpa using this
      exact Nat.le_trans (Nat.pow_le_pow_right hp.pos (by omega : _ ≤ m + 1)) hle
    · simpa using ihm

/-- If `p^2 > n` and `n < 3 * p` and `p ≤ k` and `p ≤ n - k`, then `vp p (choose n k) = 0`. -/
theorem vp_choose_eq_zero_of_third {p n k : Nat} (hp : IsPrime p) (hkn : k ≤ n)
    (hp2 : n < p * p) (hp3 : n < 3 * p) (hpk : p ≤ k) (hpnk : p ≤ n - k) :
    vp p (choose n k) = 0 := by
  have heq := choose_mul_fact_mul_fact hkn
  have hvp_eq : vp p (choose n k) + vp p (fact k) + vp p (fact (n - k)) = vp p (fact n) := by
    rw [← vp_mul hp (choose_pos hkn) (fact_pos k),
        ← vp_mul hp (Nat.mul_pos (choose_pos hkn) (fact_pos k)) (fact_pos (n - k)), heq]
  have hvp_small : ∀ a, a ≤ n → vp p (fact a) = a / p := by
    intro a ha
    rw [vp_fact hp a]
    cases a with
    | zero => simp [sumRange]
    | succ a =>
      suffices ∀ m, m ≥ 1 → sumRange (fun j => (a + 1) / p ^ (j + 1)) m = (a + 1) / p from
        this (a + 1) (Nat.succ_pos a)
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        cases m with
        | zero => simp [sumRange]
        | succ m =>
          simp only [sumRange]
          have hpow : p * p ≤ p ^ (m + 2) := by
            have : p ^ 2 ≤ p ^ (m + 2) := Nat.pow_le_pow_right hp.pos (by omega)
            simpa [Nat.pow_succ] using this
          have hzero : (a + 1) / p ^ (m + 2) = 0 := Nat.div_eq_of_lt (by omega)
          rw [hzero, Nat.add_zero]
          exact ihm (Nat.succ_pos m)
  rw [hvp_small n (Nat.le_refl n), hvp_small k hkn, hvp_small (n - k) (Nat.sub_le n k)] at hvp_eq
  have h1 : n / p ≤ 2 := by
    have : n / p < 3 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp3)
    omega
  have h2 : 1 ≤ k / p := div_pos_of_le hpk hp.pos
  have h3 : 1 ≤ (n - k) / p := div_pos_of_le hpnk hp.pos
  omega

/-- If `p^2 > n`, then `vp p (choose n k) ≤ 1`. -/
theorem vp_choose_le_one_of_sq_gt {p n k : Nat} (hp : IsPrime p) (hn : 1 ≤ n) (hkn : k ≤ n)
    (hp2 : n < p * p) : vp p (choose n k) ≤ 1 := by
  have h := pow_vp_choose_le hp hn hkn
  apply Nat.le_of_not_lt
  intro hgt
  have hge2 : 2 ≤ vp p (choose n k) := hgt
  have hpow : p * p ≤ p ^ vp p (choose n k) := by
    have : p ^ 2 ≤ p ^ vp p (choose n k) := Nat.pow_le_pow_right hp.pos hge2
    simpa [Nat.pow_succ] using this
  omega

private theorem dvd_of_forall_vp_le {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (hvp_all : ∀ p, IsPrime p → vp p a ≤ vp p b) : a ∣ b := by
  revert b ha hb hvp_all
  induction a using strongInd with
  | _ a ih =>
    intro b ha hb hvp_all
    by_cases ha1 : a = 1
    · subst ha1; exact Nat.one_dvd b
    · have ha2 : 2 ≤ a := by omega
      rcases exists_prime_dvd ha2 with ⟨p, hp, hpa⟩
      have hvpa : 1 ≤ vp p a := (dvd_pow_iff_le_vp hp.1 ha).mp (by simpa using hpa)
      have hvpb : 1 ≤ vp p b := Nat.le_trans hvpa (hvp_all p hp)
      have hpb : p ∣ b := by simpa using (dvd_pow_iff_le_vp hp.1 hb).mpr hvpb
      rcases hpa with ⟨a', ha'⟩
      rcases hpb with ⟨b', hb'⟩
      have ha'pos : 0 < a' := by cases a' <;> simp_all
      have hb'pos : 0 < b' := by cases b' <;> simp_all
      have ha'lt : a' < a := by
        have : 1 * a' < p * a' := Nat.mul_lt_mul_of_pos_right (by have := hp.1; omega) ha'pos
        omega
      have hsub : a' ∣ b' := by
        apply ih a' ha'lt (b := b') ha'pos hb'pos
        intro q hq
        have hqall := hvp_all q hq
        rw [ha', hb', vp_mul hq hp.pos ha'pos, vp_mul hq hp.pos hb'pos] at hqall
        omega
      rw [ha', hb']
      exact Nat.mul_dvd_mul_left p hsub

/-- Exact divisibility: `choose (m + k) k ∣ L k m` (and hence `choose (m + k) k ≤ L k m`). -/
theorem choose_dvd_L (m k : Nat) : choose (m + k) k ∣ L k m := by
  apply dvd_of_forall_vp_le (choose_pos (by omega)) (L_pos k m)
  intro p hp
  let r := vp p (L k m)
  have heq := choose_mul_fact_mul_fact (n := m + k) (k := k) (by omega)
  have hsub : m + k - k = m := by omega
  rw [hsub] at heq
  have hvp_eq : vp p (choose (m + k) k) + vp p (fact k) + vp p (fact m) = vp p (fact (m + k)) := by
    rw [← vp_mul hp (choose_pos (by omega)) (fact_pos k),
        ← vp_mul hp (Nat.mul_pos (choose_pos (by omega)) (fact_pos k)) (fact_pos m), heq]
  rw [vp_fact hp (m + k), vp_fact hp k, vp_fact hp m,
      sumRange_div_pad hp (show k ≤ m + k by omega),
      sumRange_div_pad hp (show m ≤ m + k by omega)] at hvp_eq
  have hterm : ∀ j, (m + k) / p ^ (j + 1) ≤
      k / p ^ (j + 1) + m / p ^ (j + 1) + (if j < r then 1 else 0) := by
    intro j
    let d := p ^ (j + 1)
    have hd : 0 < d := Nat.pow_pos hp.pos
    by_cases hjr : j < r
    · rw [if_pos hjr]
      have h1 := Nat.div_add_mod k d
      have h2 := Nat.div_add_mod m d
      have h3 : k % d < d := Nat.mod_lt k hd
      have h4 : m % d < d := Nat.mod_lt m hd
      have h5 : m + k < d * (k / d + m / d + 2) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_two]; omega
      have h6 : (m + k) / d < k / d + m / d + 2 := Nat.div_lt_of_lt_mul h5
      exact Nat.le_of_lt_succ h6
    · rw [if_neg hjr, Nat.add_zero]
      have hndvd : ∀ i, 1 ≤ i → i ≤ k → ¬ (d ∣ (m + i)) := by
        intro i hi1 hik hdiv
        have hL : d ∣ L k m := Nat.dvd_trans hdiv (dvd_L_of_mem hi1 hik)
        have hle : j + 1 ≤ r := (dvd_pow_iff_le_vp hp.1 (L_pos k m)).mp hL
        omega
      have heq_div : ∀ t, (∀ i, 1 ≤ i → i ≤ t → ¬ (d ∣ (m + i))) → (m + t) / d = m / d := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t' iht =>
          intro hnd
          have hprev := iht (fun i hi1 hit => hnd i hi1 (by omega))
          have hnot : ¬ (d ∣ (m + t' + 1)) := by
            have := hnd (t' + 1) (by omega) (Nat.le_refl _)
            rwa [← Nat.add_assoc] at this
          have hstep := div_succ_eq_add_ite (m + t') d hd
          rw [if_neg hnot] at hstep
          simp only [Nat.add_zero] at hstep
          rw [← Nat.add_assoc, hstep, hprev]
      rw [heq_div k hndvd]
      exact Nat.le_add_left _ _
  have hsum_le : sumRange (fun j => (m + k) / p ^ (j + 1)) (m + k) ≤
      sumRange (fun j => k / p ^ (j + 1)) (m + k) +
      sumRange (fun j => m / p ^ (j + 1)) (m + k) +
      sumRange (fun j => if j < r then 1 else 0) (m + k) := by
    rw [← sumRange_add, ← sumRange_add]
    exact sumRange_le_of_le (fun j _ => hterm j)
  have hcount : ∀ t, sumRange (fun j => if j < r then 1 else 0) t ≤ r := by
    intro t
    induction t with
    | zero => simp [sumRange]
    | succ t iht =>
      simp only [sumRange]
      split
      · have : sumRange (fun j => if j < r then 1 else 0) t ≤ t := by
          simpa using sumRange_le_mul (f := fun j => if j < r then 1 else 0) (n := t) (B := 1)
            (fun j _ => by (try dsimp only); split <;> omega)
        omega
      · omega
  have := hcount (m + k)
  omega

theorem choose_le_L (m k : Nat) : choose (m + k) k ≤ L k m :=
  Nat.le_of_dvd (L_pos k m) (choose_dvd_L m k)

/-! ## 5. Prime Counting `pi`, Primorial `primorial ≤ 4^(n-1)`, and Prime-Power Products -/

def pi : Nat → Nat
  | 0 => 0
  | n + 1 => pi n + if isPrimeBool (n + 1) then 1 else 0

theorem pi_mono {a b : Nat} (h : a ≤ b) : pi a ≤ pi b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl 0
  | succ b ih =>
    by_cases hab : a ≤ b
    · exact Nat.le_trans (ih hab) (Nat.le_add_right _ _)
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

private theorem pi_step6 (m : Nat) (hm : 4 ≤ m) : pi (m + 6) ≤ pi m + 2 := by
  have hnotp : ∀ x, 4 ≤ x → (x % 2 = 0 ∨ x % 3 = 0) → isPrimeBool x = false := by
    intro x hx hdiv
    cases h : isPrimeBool x with
    | false => rfl
    | true =>
      exfalso
      have hp := (isPrimeBool_iff x).mp h
      rcases hdiv with h2 | h3
      · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h2) with h1 | h2' <;> omega
      · rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h3) with h1 | h3' <;> omega
  have hite : ∀ b : Bool, (if b = true then (1 : Nat) else 0) ≤ 1 := fun b => by cases b <;> decide
  have hite_f : ∀ x, isPrimeBool x = false → (if isPrimeBool x = true then (1 : Nat) else 0) = 0 := by
    intro x hx; rw [hx]; rfl
  have hexp : pi (m + 6) = pi m +
      (if isPrimeBool (m + 1) = true then 1 else 0) +
      (if isPrimeBool (m + 2) = true then 1 else 0) +
      (if isPrimeBool (m + 3) = true then 1 else 0) +
      (if isPrimeBool (m + 4) = true then 1 else 0) +
      (if isPrimeBool (m + 5) = true then 1 else 0) +
      (if isPrimeBool (m + 6) = true then 1 else 0) := rfl
  rw [hexp]
  have b1 := hite (isPrimeBool (m + 1))
  have b2 := hite (isPrimeBool (m + 2))
  have b3 := hite (isPrimeBool (m + 3))
  have b4 := hite (isPrimeBool (m + 4))
  have b5 := hite (isPrimeBool (m + 5))
  have b6 := hite (isPrimeBool (m + 6))
  have h6 : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases h6 with h0 | h1 | h2 | h3 | h4 | h5
  · rw [hite_f (m+2) (hnotp (m+2) (by omega) (Or.inl (by omega))),
        hite_f (m+3) (hnotp (m+3) (by omega) (Or.inr (by omega))),
        hite_f (m+4) (hnotp (m+4) (by omega) (Or.inl (by omega))),
        hite_f (m+6) (hnotp (m+6) (by omega) (Or.inl (by omega)))]
    omega
  · rw [hite_f (m+1) (hnotp (m+1) (by omega) (Or.inl (by omega))),
        hite_f (m+2) (hnotp (m+2) (by omega) (Or.inr (by omega))),
        hite_f (m+3) (hnotp (m+3) (by omega) (Or.inl (by omega))),
        hite_f (m+5) (hnotp (m+5) (by omega) (Or.inl (by omega)))]
    omega
  · rw [hite_f (m+1) (hnotp (m+1) (by omega) (Or.inr (by omega))),
        hite_f (m+2) (hnotp (m+2) (by omega) (Or.inl (by omega))),
        hite_f (m+4) (hnotp (m+4) (by omega) (Or.inl (by omega))),
        hite_f (m+6) (hnotp (m+6) (by omega) (Or.inl (by omega)))]
    omega
  · rw [hite_f (m+1) (hnotp (m+1) (by omega) (Or.inl (by omega))),
        hite_f (m+3) (hnotp (m+3) (by omega) (Or.inl (by omega))),
        hite_f (m+5) (hnotp (m+5) (by omega) (Or.inl (by omega))),
        hite_f (m+6) (hnotp (m+6) (by omega) (Or.inr (by omega)))]
    omega
  · rw [hite_f (m+2) (hnotp (m+2) (by omega) (Or.inl (by omega))),
        hite_f (m+4) (hnotp (m+4) (by omega) (Or.inl (by omega))),
        hite_f (m+5) (hnotp (m+5) (by omega) (Or.inr (by omega))),
        hite_f (m+6) (hnotp (m+6) (by omega) (Or.inl (by omega)))]
    omega
  · rw [hite_f (m+1) (hnotp (m+1) (by omega) (Or.inl (by omega))),
        hite_f (m+3) (hnotp (m+3) (by omega) (Or.inl (by omega))),
        hite_f (m+4) (hnotp (m+4) (by omega) (Or.inr (by omega))),
        hite_f (m+5) (hnotp (m+5) (by omega) (Or.inl (by omega)))]
    omega

/-- Elementary bound: `pi n ≤ n / 3 + 2` (since every prime > 3 is ≡ 1 or 5 mod 6). -/
theorem pi_le_div_three_add_two (n : Nat) : pi n ≤ n / 3 + 2 := by
  induction n using strongInd with
  | _ n ih =>
    by_cases hn : n < 10
    · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
             n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have h1 := pi_step6 (n - 6) (by omega)
      have h2 := ih (n - 6) (by omega)
      have heq : n - 6 + 6 = n := by omega
      rw [heq] at h1
      omega

def primorial : Nat → Nat
  | 0 => 1
  | n + 1 => if isPrimeBool (n + 1) then (n + 1) * primorial n else primorial n

theorem primorial_pos (n : Nat) : 0 < primorial n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    simp only [primorial]
    split
    · exact Nat.mul_pos (Nat.succ_pos n) ih
    · exact ih

theorem primorial_mono {a b : Nat} (h : a ≤ b) : primorial a ≤ primorial b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl 1
  | succ b ih =>
    by_cases hab : a ≤ b
    · have h1 := ih hab
      simp only [primorial]
      split
      · exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ (Nat.succ_pos b))
      · exact h1
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

/-- Product of primes in `(a, b]`. -/
def primorialRange (a : Nat) : Nat → Nat
  | 0 => 1
  | b + 1 =>
    if a < b + 1 ∧ isPrimeBool (b + 1) then (b + 1) * primorialRange a b
    else primorialRange a b

theorem primorial_eq_mul_range {a b : Nat} (h : a ≤ b) :
    primorial b = primorial a * primorialRange a b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ b ih =>
    by_cases hab : a ≤ b
    · simp only [primorial, primorialRange]
      have hlt : a < b + 1 := by omega
      simp only [hlt, true_and]
      split
      · rw [ih hab, Nat.mul_left_comm]
      · exact ih hab
    · have heq : a = b + 1 := by omega
      subst heq
      suffices ∀ c, c ≤ b + 1 → primorialRange (b + 1) c = 1 by
        rw [this (b + 1) (Nat.le_refl _), Nat.mul_one]
      intro c hc
      induction c with
      | zero => rfl
      | succ c ihc =>
        simp only [primorialRange]
        have hnot : ¬ (b + 1 < c + 1) := by omega
        simp only [hnot, false_and, ↓reduceIte]
        exact ihc (by omega)

theorem primorialRange_dvd_of_prime_dvd {a b M : Nat}
    (h : ∀ p, IsPrime p → a < p → p ≤ b → p ∣ M) :
    primorialRange a b ∣ M := by
  suffices hboth : primorialRange a b ∣ M ∧
      ∀ q, IsPrime q → b < q → Nat.gcd q (primorialRange a b) = 1 from hboth.1
  induction b with
  | zero =>
    exact ⟨Nat.one_dvd M, fun q _ _ => Nat.gcd_one_right q⟩
  | succ b ih =>
    have ⟨hdvd, hcop⟩ := ih (fun p hp ha hb => h p hp ha (by omega))
    simp only [primorialRange]
    split
    · rename_i hcond
      have hp : IsPrime (b + 1) := (isPrimeBool_iff (b + 1)).mp hcond.2
      have h1 : (b + 1) ∣ M := h (b + 1) hp hcond.1 (Nat.le_refl _)
      have h2 : Nat.gcd (b + 1) (primorialRange a b) = 1 := hcop (b + 1) hp (Nat.lt_succ_self b)
      refine ⟨coprime_dvd_mul_right h2 h1 hdvd, fun q hq hbq => ?_⟩
      apply hq.coprime_of_not_dvd
      intro hqmul
      rcases hq.dvd_mul hqmul with hq1 | hq2
      · have := hq.eq_of_dvd hp hq1; omega
      · have hqcop := hcop q hq (by omega)
        have hqd : q ∣ Nat.gcd q (primorialRange a b) := Nat.dvd_gcd (Nat.dvd_refl q) hq2
        rw [hqcop] at hqd
        have := Nat.le_of_dvd (by decide) hqd
        have := hq.1; omega
    · refine ⟨hdvd, fun q hq hbq => hcop q hq (by omega)⟩

/-- Erdős's 1932 primorial bound: `primorial n ≤ 4 ^ (n - 1)` for all `n ≥ 1`. -/
theorem primorial_le_four_pow_pred {n : Nat} (hn : 1 ≤ n) : primorial n ≤ 4 ^ (n - 1) := by
  revert hn
  induction n using strongInd with
  | _ n ih =>
    intro hn
    by_cases hle2 : n ≤ 2
    · have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> decide
    · by_cases heven : n % 2 = 0
      · have hnotp : isPrimeBool n = false := by
          cases h : isPrimeBool n with
          | false => rfl
          | true =>
            exfalso
            have hp := (isPrimeBool_iff n).mp h
            rcases hp.2 2 (Nat.dvd_of_mod_eq_zero heven) with h1 | h2 <;> omega
        have hpeq : primorial n = primorial (n - 1) := by
          cases n with
          | zero => omega
          | succ n' => simp [primorial, hnotp]
        rw [hpeq]
        exact Nat.le_trans (ih (n - 1) (by omega) (by omega))
          (Nat.pow_le_pow_right (by decide) (by omega))
      · let m := n / 2
        have hn_eq : n = 2 * m + 1 := by omega
        have hm1 : 1 ≤ m := by omega
        have hdvd_choose : primorialRange (m + 1) (2 * m + 1) ∣ choose (2 * m + 1) m := by
          apply primorialRange_dvd_of_prime_dvd
          intro p hp hgt hle
          have hfact := choose_mul_fact_mul_fact (n := 2 * m + 1) (k := m) (by omega)
          have hsub : 2 * m + 1 - m = m + 1 := by omega
          rw [hsub] at hfact
          have hp_fact : ∀ a, p ≤ a → p ∣ fact a := by
            intro a ha
            induction a with
            | zero => have := hp.1; omega
            | succ a iha =>
              simp only [fact]
              by_cases hpa : p ≤ a
              · exact dvd_mul_of_dvd_right (iha hpa)
              · have : p = a + 1 := by omega
                subst this; exact Nat.dvd_mul_right _ _
          have hp_ndvd_fact : ∀ a, a < p → ¬ (p ∣ fact a) := by
            intro a ha
            induction a with
            | zero =>
              intro h
              simp only [fact] at h
              have := Nat.le_of_dvd (by decide) h
              have := hp.1
              omega
            | succ a iha =>
              simp only [fact]
              intro h
              rcases hp.dvd_mul h with h1 | h2
              · have := Nat.le_of_dvd (Nat.succ_pos a) h1; omega
              · exact iha (by omega) h2
          have h1 : p ∣ choose (2 * m + 1) m * fact m * fact (m + 1) := by
            rw [hfact]; exact hp_fact (2 * m + 1) hle
          have h2 : p ∣ choose (2 * m + 1) m * fact m :=
            (hp.dvd_mul h1).resolve_right (hp_ndvd_fact (m + 1) hgt)
          exact (hp.dvd_mul h2).resolve_right (hp_ndvd_fact m (by omega))
        have hrange_le : primorialRange (m + 1) (2 * m + 1) ≤ 4 ^ m :=
          Nat.le_trans (Nat.le_of_dvd (choose_pos (by omega)) hdvd_choose)
            (choose_two_mul_add_one_le m)
        have hih := ih (m + 1) (by omega) (by omega)
        have hsubm : m + 1 - 1 = m := by omega
        rw [hsubm] at hih
        rw [hn_eq, primorial_eq_mul_range (show m + 1 ≤ 2 * m + 1 by omega)]
        calc primorial (m + 1) * primorialRange (m + 1) (2 * m + 1)
            ≤ 4 ^ m * 4 ^ m := Nat.mul_le_mul hih hrange_le
          _ = 4 ^ (2 * m) := by rw [← Nat.pow_add, Nat.two_mul]
          _ = 4 ^ (2 * m + 1 - 1) := by congr 1

theorem primorial_le_four_pow (n : Nat) : primorial n ≤ 4 ^ n := by
  cases n with
  | zero => decide
  | succ n =>
    exact Nat.le_trans (primorial_le_four_pow_pred (Nat.succ_pos n))
      (Nat.pow_le_pow_right (by decide) (by omega))

/-! ## 6. Prime-Power Factorization and Binomial Prime-Escape Bounds -/

def prodPrimePow (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => if isPrimeBool (n + 1) then f (n + 1) * prodPrimePow f n else prodPrimePow f n

theorem prodPrimePow_pos {f : Nat → Nat} (hf : ∀ p, IsPrime p → 0 < f p) (n : Nat) :
    0 < prodPrimePow f n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    simp only [prodPrimePow]
    split
    · rename_i h
      exact Nat.mul_pos (hf (n + 1) ((isPrimeBool_iff (n + 1)).mp h)) ih
    · exact ih

theorem prodPrimePow_le {f g : Nat → Nat} {n : Nat}
    (h : ∀ p, IsPrime p → p ≤ n → f p ≤ g p) :
    prodPrimePow f n ≤ prodPrimePow g n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    simp only [prodPrimePow]
    split
    · rename_i hp
      exact Nat.mul_le_mul (h (n + 1) ((isPrimeBool_iff _).mp hp) (Nat.le_refl _))
        (ih (fun p hpp hle => h p hpp (by omega)))
    · exact ih (fun p hpp hle => h p hpp (by omega))

theorem prodPrimePow_const (C n : Nat) : prodPrimePow (fun _ => C) n = C ^ pi n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodPrimePow, pi]
    split
    · rw [ih, Nat.pow_succ, Nat.mul_comm]
    · simpa using ih

theorem prodPrimePow_id (n : Nat) : prodPrimePow (fun p => p) n = primorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodPrimePow, primorial]
    split <;> simp [ih]

theorem prodPrimePow_mul (f g : Nat → Nat) (n : Nat) :
    prodPrimePow (fun p => f p * g p) n = prodPrimePow f n * prodPrimePow g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodPrimePow]
    split
    · rw [ih]
      rw [Nat.mul_assoc (f (n + 1)), Nat.mul_left_comm (g (n + 1)), ← Nat.mul_assoc (f (n + 1))]
    · exact ih

/-- Fundamental theorem of arithmetic (product form):
    if `M > 0` and every prime `p ∣ M` satisfies `p ≤ P`, then `M = ∏_{p ≤ P} p ^ vp p M`. -/
theorem eq_prodPrimePow_vp {M P : Nat} (hM : 0 < M)
    (hcap : ∀ p, IsPrime p → p ∣ M → p ≤ P) :
    M = prodPrimePow (fun p => p ^ vp p M) P := by
  revert hM hcap
  induction M using strongInd with
  | _ M ih =>
    intro hM hcap
    by_cases hM1 : M = 1
    · subst hM1
      suffices ∀ B, prodPrimePow (fun p => p ^ vp p 1) B = 1 from (this P).symm
      intro B
      induction B with
      | zero => rfl
      | succ B ihB =>
        simp only [prodPrimePow]
        split
        · rename_i hp
          have hpp := (isPrimeBool_iff (B + 1)).mp hp
          have hnd : ¬ (B + 1 ∣ 1) := by
            intro h; have := Nat.le_of_dvd (by decide) h; have := hpp.1; omega
          rw [vp_eq_zero_of_not_dvd hnd, Nat.pow_zero, Nat.one_mul, ihB]
        · exact ihB
    · have hM2 : 2 ≤ M := by omega
      rcases exists_prime_dvd hM2 with ⟨q, hq, hqM⟩
      have hqP : q ≤ P := hcap q hq hqM
      rcases hqM with ⟨M', hM'⟩
      have hM'pos : 0 < M' := by cases M' <;> simp_all
      have hM'lt : M' < M := by
        have : 1 * M' < q * M' := Nat.mul_lt_mul_of_pos_right (by have := hq.1; omega) hM'pos
        omega
      have hcap' : ∀ p, IsPrime p → p ∣ M' → p ≤ P := fun p hp hpM' =>
        hcap p hp (by rw [hM']; exact dvd_mul_of_dvd_right hpM')
      have hih := ih M' hM'lt hM'pos hcap'
      have hprod : ∀ B,
          prodPrimePow (fun p => p ^ vp p (q * M')) B =
          (if q ≤ B then q else 1) * prodPrimePow (fun p => p ^ vp p M') B := by
        intro B
        induction B with
        | zero =>
          have : ¬ q ≤ 0 := by have := hq.1; omega
          simp [prodPrimePow, this]
        | succ B ihB =>
          simp only [prodPrimePow]
          split
          · rename_i hpb
            have hp := (isPrimeBool_iff (B + 1)).mp hpb
            by_cases hqe : q = B + 1
            · subst hqe
              have hB : ¬ B + 1 ≤ B := by omega
              simp only [Nat.le_refl, ↓reduceIte, hB, Nat.one_mul] at ihB ⊢
              rw [ihB, vp_mul_prime hp.1 hM'pos, Nat.add_comm 1, Nat.pow_succ,
                  Nat.mul_comm _ (B + 1), Nat.mul_assoc]
            · have hvpeq : vp (B + 1) (q * M') = vp (B + 1) M' := by
                rw [vp_mul hp hq.pos hM'pos]
                have hnd : ¬ (B + 1 ∣ q) := fun h => hqe (hp.eq_of_dvd hq h).symm
                rw [vp_eq_zero_of_not_dvd hnd, Nat.zero_add]
              rw [hvpeq, ihB]
              by_cases hqB : q ≤ B
              · have hqB1 : q ≤ B + 1 := by omega
                simp only [hqB, hqB1, ↓reduceIte]
                rw [Nat.mul_left_comm]
              · have hqB1 : ¬ q ≤ B + 1 := by omega
                simp only [hqB, hqB1, ↓reduceIte, Nat.one_mul]
          · rw [ihB]
            by_cases hqB : q ≤ B
            · have hqB1 : q ≤ B + 1 := by omega
              simp [hqB, hqB1]
            · have hqB1 : ¬ q ≤ B + 1 := by
                intro h
                have heq : q = B + 1 := by omega
                have htrue := (isPrimeBool_iff (B + 1)).mpr (heq ▸ hq)
                rename_i hfalse
                exact hfalse htrue
              simp [hqB, hqB1]
      rw [hM', hprod P, if_pos hqP, ← hih]

/-- Greatest power of `p` not exceeding `N`: `p ^ ⌊log_p N⌋`. -/
def maxPrimePowAux (p N : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | fuel + 1, acc =>
    if 2 ≤ p ∧ acc * p ≤ N then maxPrimePowAux p N fuel (acc * p) else acc

def maxPrimePow (p N : Nat) : Nat := maxPrimePowAux p N N 1

private theorem acc_le_maxPrimePowAux (p N fuel acc : Nat) :
    acc ≤ maxPrimePowAux p N fuel acc := by
  induction fuel generalizing acc with
  | zero => exact Nat.le_refl acc
  | succ f ih =>
    simp only [maxPrimePowAux]
    split
    · rename_i h
      exact Nat.le_trans (Nat.le_mul_of_pos_right acc (by omega)) (ih (acc * p))
    · exact Nat.le_refl acc

private theorem maxPrimePowAux_ge {p N a : Nat} (hp : 2 ≤ p) (fuel acc : Nat)
    (hacc : 0 < acc) (ha : acc * p ^ a ≤ N) (hfuel : N ≤ acc + fuel) :
    acc * p ^ a ≤ maxPrimePowAux p N fuel acc := by
  induction a generalizing fuel acc with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one]
    exact acc_le_maxPrimePowAux p N fuel acc
  | succ a iha =>
    cases fuel with
    | zero =>
      have hge2 : 2 ≤ p ^ (a + 1) := by
        calc 2 ≤ p := hp
          _ = p ^ 1 := (Nat.pow_one p).symm
          _ ≤ p ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have : acc * 2 ≤ N := Nat.le_trans (Nat.mul_le_mul_left acc hge2) ha
      omega
    | succ f =>
      simp only [maxPrimePowAux]
      have hstep : acc * p ≤ N := by
        have h1 : p ≤ p ^ (a + 1) := by
          calc p = p ^ 1 := (Nat.pow_one p).symm
            _ ≤ p ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.le_trans (Nat.mul_le_mul_left acc h1) ha
      simp only [hp, hstep, and_self, ↓reduceIte]
      have hpow : acc * p ^ (a + 1) = (acc * p) * p ^ a := by
        rw [Nat.pow_succ, Nat.mul_comm (p ^ a) p, ← Nat.mul_assoc]
      rw [hpow] at ha ⊢
      have hlt : acc < acc * p := by
        have : acc * 1 < acc * p := Nat.mul_lt_mul_of_pos_left (by omega) hacc
        simpa using this
      exact iha f (acc * p) (Nat.mul_pos hacc (by omega)) ha (by omega)

theorem pow_le_maxPrimePow {p N a : Nat} (hp : 2 ≤ p) (h : p ^ a ≤ N) :
    p ^ a ≤ maxPrimePow p N := by
  have := maxPrimePowAux_ge hp N 1 Nat.zero_lt_one (by simpa using h) (by omega)
  simpa [maxPrimePow] using this

/-- Product `∏_{p ≤ P} p ^ ⌊log_p N⌋`. -/
def maxPrimePowProd (P N : Nat) : Nat := prodPrimePow (fun p => maxPrimePow p N) P

/-- Exact Binomial Prime-Escape Bound:
    if every prime dividing `choose (m + k) k` is `≤ P`, then
    `choose (m + k) k ≤ maxPrimePowProd P (m + k)`. -/
theorem choose_le_maxPrimePowProd {m k P : Nat} (hmk : 1 ≤ m + k)
    (hcap : ∀ p, IsPrime p → p ∣ choose (m + k) k → p ≤ P) :
    choose (m + k) k ≤ maxPrimePowProd P (m + k) := by
  rw [eq_prodPrimePow_vp (choose_pos (by omega)) hcap]
  unfold maxPrimePowProd
  apply prodPrimePow_le
  intro p hp _
  exact pow_le_maxPrimePow hp.1 (pow_vp_choose_le hp hmk (by omega))

/-- Polynomial Binomial Prime-Escape Bound:
    if every prime dividing `choose (m + k) k` is `≤ P`, then
    `choose (m + k) k ≤ (m + k) ^ pi P`. -/
theorem choose_le_pow_pi {m k P : Nat} (hmk : 1 ≤ m + k)
    (hcap : ∀ p, IsPrime p → p ∣ choose (m + k) k → p ≤ P) :
    choose (m + k) k ≤ (m + k) ^ pi P := by
  rw [eq_prodPrimePow_vp (choose_pos (by omega)) hcap, ← prodPrimePow_const]
  apply prodPrimePow_le
  intro p hp _
  exact pow_vp_choose_le hp hmk (by omega)

/-- Unified Primorial + Square-Root Binomial Bound:
    if every prime dividing `choose N K` is `≤ P`, and every prime `p` with `Q < p ≤ P`
    and `N < p * p` has `vp p (choose N K) = 0`, then
    `choose N K ≤ N ^ pi (isqrt N) * primorial (min P Q)`. -/
theorem choose_le_sqrt_mul_primorial {N K P Q : Nat} (hN : 1 ≤ N) (hKN : K ≤ N)
    (hcap : ∀ p, IsPrime p → p ∣ choose N K → p ≤ P)
    (hvanish : ∀ p, IsPrime p → Q < p → p ≤ P → N < p * p → vp p (choose N K) = 0) :
    choose N K ≤ N ^ pi (isqrt N) * primorial (min P Q) := by
  rw [eq_prodPrimePow_vp (choose_pos hKN) hcap]
  have hpoint : ∀ p, IsPrime p → p ≤ P →
      p ^ vp p (choose N K) ≤
      (if p ≤ isqrt N then N else 1) * (if p ≤ min P Q then p else 1) := by
    intro p hp hpP
    by_cases hsq : p ≤ isqrt N
    · rw [if_pos hsq]
      have h1 : p ^ vp p (choose N K) ≤ N := pow_vp_choose_le hp hN hKN
      have h2 : 1 ≤ (if p ≤ min P Q then p else 1) := by
        split
        · exact hp.pos
        · exact Nat.le_refl 1
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right N h2)
    · rw [if_neg hsq, Nat.one_mul]
      have hgt : N < p * p := by
        have h1 := lt_succ_isqrt_sq N
        have hlt : isqrt N + 1 ≤ p := by omega
        have hsq2 : (isqrt N + 1) * (isqrt N + 1) ≤ p * p := Nat.mul_le_mul hlt hlt
        omega
      by_cases hQ : p ≤ Q
      · have hmin : p ≤ min P Q := Nat.le_min.mpr ⟨hpP, hQ⟩
        rw [if_pos hmin]
        have hle1 : vp p (choose N K) ≤ 1 := vp_choose_le_one_of_sq_gt hp hN hKN hgt
        exact Nat.le_trans (Nat.pow_le_pow_right hp.pos hle1) (by rw [Nat.pow_one]; exact Nat.le_refl p)
      · have hmin : ¬ p ≤ min P Q := by omega
        rw [if_neg hmin]
        rw [hvanish p hp (by omega) hpP hgt, Nat.pow_zero]
        exact Nat.le_refl 1
  have h1 := prodPrimePow_le hpoint
  rw [prodPrimePow_mul] at h1
  have hite : ∀ (f : Nat → Nat) (S B : Nat),
      prodPrimePow (fun p => if p ≤ S then f p else 1) B = prodPrimePow f (min B S) := by
    intro f S B
    induction B with
    | zero => simp [prodPrimePow]
    | succ B ihB =>
      simp only [prodPrimePow]
      by_cases hB : B + 1 ≤ S
      · have hmin1 : min (B + 1) S = B + 1 := Nat.min_eq_left hB
        have hmin2 : min B S = B := Nat.min_eq_left (by omega)
        rw [hmin2] at ihB
        rw [hmin1]
        simp only [prodPrimePow, hB, ↓reduceIte, ihB]
      · have hmin : min (B + 1) S = min B S := by omega
        rw [hmin, ← ihB]
        simp only [hB, ↓reduceIte, Nat.one_mul]
        split <;> rfl
  rw [hite (fun _ => N) (isqrt N) P, prodPrimePow_const,
      hite (fun p => p) (min P Q) P, prodPrimePow_id] at h1
  have hmin1 : min P (isqrt N) ≤ isqrt N := Nat.min_le_right _ _
  have hmin2 : min P (min P Q) = min P Q := by omega
  rw [hmin2] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN (pi_mono hmin1)))

end Erdos677Core
