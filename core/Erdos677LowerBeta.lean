/-!
# Erdős Problem #677 — Kernel-Verified Lower-β Exclusion in Pure Lean 4.14.0 (`Init`-only)

Target: Prove unconditionally that for all integers `k ≥ 1` and `m ≥ n + k`,
  `lcm(m + 1, ..., m + k) ≠ lcm(n + 1, ..., n + k)`.

This file is 100% self-contained in pure Lean 4.14.0 (`Init`-only, zero Mathlib,
zero `sorry`, zero custom `axiom`, zero `native_decide`).
-/

namespace Erdos677LowerBeta

/-! ## Section 1: Elementary Number Theory & Prime-Power Valuations -/

/-- Primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1
theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := by have := hp.1; omega
theorem IsPrime.ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by have := hp.1; omega

/-- Helper for decidable primality check via trial division up to `√n`. -/
def noDivFrom (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) fuel'

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else noDivFrom n 2 n

theorem noDivFrom_sound : ∀ fuel n d,
    noDivFrom n d fuel = true →
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → ¬ (k ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n d _ k hk1 hk2 _
    omega
  | succ fuel' ih =>
    intro n d h k hk1 hk2 hsq hdvd
    unfold noDivFrom at h
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · simp only [hgt, ↓reduceIte] at h
      by_cases hmod : (n % d == 0)
      · simp only [hmod, ↓reduceIte] at h
        contradiction
      · simp only [hmod, ↓reduceIte] at h
        by_cases hkd : k = d
        · subst hkd
          have : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [this] at hmod
        · exact ih n (d + 1) h k (by omega) (by omega) hsq hdvd

theorem isPrime_of_isPrimeBool {n : Nat} (h : isPrimeBool n = true) : IsPrime n := by
  unfold isPrimeBool at h
  by_cases hlt : n < 2
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    refine ⟨by omega, ?_⟩
    intro d hd
    have hpos : 0 < n := by omega
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
    have hd_le : d ≤ n := Nat.le_of_dvd hpos hd
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdn : d = n
      · exact Or.inr hdn
      · exfalso
        rcases hd with ⟨q, hq⟩
        have hq_pos : 0 < q := by
          cases q with
          | zero => simp at hq; omega
          | succ _ => exact Nat.succ_pos _
        have hq_ge2 : 2 ≤ q := by
          by_cases hq1 : q = 1
          · subst hq1; simp at hq; exact absurd hq.symm hdn
          · omega
        have hd_ge2 : 2 ≤ d := by omega
        by_cases hle : d ≤ q
        · have hsq : d * d ≤ n := by rw [hq]; exact Nat.mul_le_mul_left d hle
          exact noDivFrom_sound n n 2 h d hd_ge2 (by omega) hsq ⟨q, hq⟩
        · have hql : q ≤ d := by omega
          have hsq : q * q ≤ n := by
            rw [hq, Nat.mul_comm d q]
            exact Nat.mul_le_mul_left q hql
          have hq_le : q ≤ n := Nat.le_of_dvd hpos ⟨d, by rw [hq, Nat.mul_comm]⟩
          exact noDivFrom_sound n n 2 h q hq_ge2 (by omega) hsq ⟨d, by rw [hq, Nat.mul_comm]⟩

/-- Every integer `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd : ∀ n, 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · unfold IsPrime at hp
      have hnot : ¬ (∀ d, d ∣ n → d = 1 ∨ d = n) := fun h => hp ⟨hn, h⟩
      have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hnot
        intro d hd
        apply Classical.byContradiction
        intro hne
        apply hno
        exact ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hd_lt : d < n := by omega
      rcases ih d hd_lt (by omega) with ⟨p, hp_prime, hp_dvd⟩
      exact ⟨p, hp_prime, Nat.dvd_trans hp_dvd hd⟩

/-- Elementary Bezout / coprime divisibility lemma in pure `Init`:
    if `Nat.gcd p a = 1` and `p ∣ a * b`, then `p ∣ b`. -/
theorem dvd_of_gcd_eq_one_mul {p a b : Nat} (hcop : Nat.gcd p a = 1) (hdvd : p ∣ a * b) :
    p ∣ b := by
  have h1 : p ∣ Nat.gcd (p * b) (a * b) := by
    apply Nat.dvd_gcd
    · exact Nat.dvd_mul_right p b
    · exact hdvd
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h1
  exact h1

/-- Coprimality with a prime when it does not divide `a`. -/
theorem IsPrime.gcd_eq_one {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd p a = 1 := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | hp'
  · exact h1
  · exfalso
    apply hnd
    rw [← hp']
    exact Nat.gcd_dvd_right p a

/-- Euclid's Lemma: if `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (dvd_of_gcd_eq_one_mul (hp.gcd_eq_one ha) h)

/-- If `p` is prime and `p ∣ a ^ k`, then `p ∣ a`. -/
theorem IsPrime.dvd_of_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) :
    p ∣ a := by
  induction k with
  | zero =>
    simp at h
    exact absurd h hp.ne_one
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact ih h1
    · exact h2

/-- Cancellation for `Nat` multiplication inequality. -/
theorem le_of_mul_le_mul_right_pos {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hlt : b < a := by omega
    have : b * c < a * c := Nat.mul_lt_mul_of_pos_right hlt hc
    omega

theorem div_le_div_right_nat {a b c : Nat} (hab : a ≤ b) : a / c ≤ b / c := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hc_pos : 0 < c := by omega
    by_cases hle : a / c ≤ b / c
    · exact hle
    · exfalso
      have h1 : b / c + 1 ≤ a / c := by omega
      have h2 : c * (b / c + 1) ≤ c * (a / c) := Nat.mul_le_mul_left c h1
      have h3 : c * (a / c) ≤ a := Nat.mul_div_le a c
      have h4 : b < c * (b / c + 1) := by
        have := Nat.div_add_mod b c
        have := Nat.mod_lt b hc_pos
        rw [Nat.mul_succ]; omega
      omega

/-- `p`-adic valuation `padicVal p n` via structural fuel recursion. -/
def padicValAux (p n : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    if p < 2 ∨ n == 0 then 0
    else if n % p == 0 then 1 + padicValAux p (n / p) fuel
    else 0

def padicVal (p n : Nat) : Nat := padicValAux p n n

theorem padicValAux_eq_of_le : ∀ fuel1 fuel2 p n,
    2 ≤ p → n ≤ fuel1 → n ≤ fuel2 →
    padicValAux p n fuel1 = padicValAux p n fuel2 := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 p n hp h1 _
    have hn : n = 0 := by omega
    subst hn
    cases fuel2 <;> simp [padicValAux]
  | succ f1 ih =>
    intro fuel2 p n hp h1 h2
    cases fuel2 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      simp [padicValAux]
    | succ f2 =>
      unfold padicValAux
      have hp2 : ¬ (p < 2) := by omega
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [hp2, hn, beq_iff_eq, or_self, ↓reduceIte]
        by_cases hmod : n % p = 0
        · simp only [hmod, ↓reduceIte]
          have hdiv : n / p < n := Nat.div_lt_self (by omega) (by omega)
          congr 1
          exact ih f2 p (n / p) hp (by omega) (by omega)
        · simp [hmod]

theorem padicVal_eq_zero_of_not_dvd {p n : Nat} (hp : 2 ≤ p) (hnd : ¬ (p ∣ n)) :
    padicVal p n = 0 := by
  unfold padicVal
  cases n with
  | zero => exact absurd (Nat.dvd_zero p) hnd
  | succ n' =>
    unfold padicValAux
    have hp2 : ¬ (p < 2) := by omega
    have hmod : (n' + 1) % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    simp [hp2, hmod]

theorem padicVal_mul_prime {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    padicVal p (p * n) = 1 + padicVal p n := by
  unfold padicVal
  have hpos : 0 < p * n := Nat.mul_pos (by omega) hn
  cases hpn : p * n with
  | zero => omega
  | succ m =>
    conv => lhs; unfold padicValAux
    have hp2 : ¬ (p < 2) := by omega
    have hmod : (m + 1) % p = 0 := by rw [← hpn]; exact Nat.mul_mod_right p n
    have hdiv : (m + 1) / p = n := by rw [← hpn]; exact Nat.mul_div_right n (by omega)
    have hcond : ¬ (p < 2 ∨ (m + 1 == 0) = true) := by simp [hp2]
    rw [if_neg hcond]
    have hmodb : ((m + 1) % p == 0) = true := by simp [hmod]
    rw [if_pos hmodb, hdiv]
    congr 1
    have hle : n ≤ m := by
      have : 2 * n ≤ p * n := Nat.mul_le_mul_right n hp
      omega
    exact padicValAux_eq_of_le m n p n hp hle (Nat.le_refl n)

theorem pow_padicVal_dvd_and_not_succ : ∀ n p, 2 ≤ p → 0 < n →
    p ^ padicVal p n ∣ n ∧ ¬ (p ^ (padicVal p n + 1) ∣ n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hp hn
    by_cases hd : p ∣ n
    · rcases hd with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        cases q with
        | zero => simp at hq; omega
        | succ _ => exact Nat.succ_pos _
      have hq_lt : q < n := by
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp
        omega
      have hv : padicVal p n = 1 + padicVal p q := by
        rw [hq]; exact padicVal_mul_prime hp hq_pos
      rcases ih q hq_lt p hp hq_pos with ⟨h1, h2⟩
      rw [hv, hq]
      constructor
      · rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm (p ^ padicVal p q) p]
        exact Nat.mul_dvd_mul_left p h1
      · intro hbad
        rw [Nat.add_comm 1 (padicVal p q), Nat.pow_succ, Nat.mul_comm _ p] at hbad
        have hbad' : p ^ (padicVal p q + 1) ∣ q := by
          rcases hbad with ⟨c, hc⟩
          rw [Nat.mul_assoc] at hc
          exact ⟨c, Nat.eq_of_mul_eq_mul_left (by omega) hc⟩
        exact h2 hbad'
    · have hv : padicVal p n = 0 := padicVal_eq_zero_of_not_dvd hp hd
      rw [hv]
      simp [hd]

theorem pow_dvd_iff_le_padicVal {p n a : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    p ^ a ∣ n ↔ a ≤ padicVal p n := by
  rcases pow_padicVal_dvd_and_not_succ n p hp hn with ⟨h1, h2⟩
  constructor
  · intro ha
    by_cases hle : a ≤ padicVal p n
    · exact hle
    · exfalso
      have hlt : padicVal p n + 1 ≤ a := by omega
      have hdvd : p ^ (padicVal p n + 1) ∣ p ^ a := Nat.pow_dvd_pow p hlt
      exact h2 (Nat.dvd_trans hdvd ha)
  · intro hle
    exact Nat.dvd_trans (Nat.pow_dvd_pow p hle) h1

theorem padicVal_mul {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    padicVal p (a * b) = padicVal p a + padicVal p b := by
  rcases pow_padicVal_dvd_and_not_succ a p hp.1 ha with ⟨⟨a', ha'⟩, hna⟩
  rcases pow_padicVal_dvd_and_not_succ b p hp.1 hb with ⟨⟨b', hb'⟩, hnb⟩
  have hnda : ¬ (p ∣ a') := by
    intro ⟨c, hc⟩
    apply hna
    refine ⟨c, ?_⟩
    calc a = p ^ padicVal p a * a' := ha'
      _ = p ^ padicVal p a * (p * c) := by rw [hc]
      _ = p ^ (padicVal p a + 1) * c := by rw [Nat.pow_succ]; ac_rfl
  have hndb : ¬ (p ∣ b') := by
    intro ⟨c, hc⟩
    apply hnb
    refine ⟨c, ?_⟩
    calc b = p ^ padicVal p b * b' := hb'
      _ = p ^ padicVal p b * (p * c) := by rw [hc]
      _ = p ^ (padicVal p b + 1) * c := by rw [Nat.pow_succ]; ac_rfl
  have hndab : ¬ (p ∣ a' * b') := fun h =>
    (hp.dvd_mul h).elim hnda hndb
  have hprod : a * b = p ^ (padicVal p a + padicVal p b) * (a' * b') := by
    calc a * b = (p ^ padicVal p a * a') * (p ^ padicVal p b * b') := by
          conv => lhs; rw [ha', hb']
      _ = p ^ (padicVal p a + padicVal p b) * (a' * b') := by rw [Nat.pow_add]; ac_rfl
  have hge : padicVal p a + padicVal p b ≤ padicVal p (a * b) := by
    rw [← pow_dvd_iff_le_padicVal hp.1 (Nat.mul_pos ha hb)]
    exact ⟨a' * b', hprod⟩
  have hle : padicVal p (a * b) ≤ padicVal p a + padicVal p b := by
    by_cases h : padicVal p (a * b) ≤ padicVal p a + padicVal p b
    · exact h
    · exfalso
      have hsucc : padicVal p a + padicVal p b + 1 ≤ padicVal p (a * b) := by omega
      have hd : p ^ (padicVal p a + padicVal p b + 1) ∣ a * b :=
        (pow_dvd_iff_le_padicVal hp.1 (Nat.mul_pos ha hb)).mpr hsucc
      rw [hprod, Nat.pow_succ] at hd
      rcases hd with ⟨c, hc⟩
      have hppos : 0 < p ^ (padicVal p a + padicVal p b) := Nat.pow_pos hp.pos
      have hc' : a' * b' = p * c := by
        apply Nat.eq_of_mul_eq_mul_left hppos
        rw [hc]; ac_rfl
      exact hndab ⟨c, hc'⟩
  omega

/-- Fundamental divisibility criterion via `p`-adic valuations. -/
theorem dvd_of_forall_padicVal_le : ∀ a b, 0 < a → 0 < b →
    (∀ p, IsPrime p → padicVal p a ≤ padicVal p b) → a ∣ b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb hval
    by_cases ha1 : a = 1
    · subst ha1; exact Nat.one_dvd b
    · rcases exists_prime_dvd a (by omega) with ⟨p, hp, ⟨a', ha'⟩⟩
      have ha'_pos : 0 < a' := by
        cases a' with
        | zero => simp at ha'; omega
        | succ _ => exact Nat.succ_pos _
      have hpa : 1 ≤ padicVal p a := by
        rw [← pow_dvd_iff_le_padicVal hp.1 ha, Nat.pow_one]
        exact ⟨a', ha'⟩
      have hpb : 1 ≤ padicVal p b := Nat.le_trans hpa (hval p hp)
      have hpb_dvd : p ∣ b := by
        rw [← Nat.pow_one p, pow_dvd_iff_le_padicVal hp.1 hb]
        exact hpb
      rcases hpb_dvd with ⟨b', hb'⟩
      have hb'_pos : 0 < b' := by
        cases b' with
        | zero => simp at hb'; omega
        | succ _ => exact Nat.succ_pos _
      have ha'_lt : a' < a := by
        have : 2 * a' ≤ p * a' := Nat.mul_le_mul_right a' hp.1
        omega
      have hsub : a' ∣ b' := by
        apply ih a' ha'_lt b' ha'_pos hb'_pos
        intro q hq
        have hqle := hval q hq
        rw [ha', hb', padicVal_mul hq hp.pos ha'_pos, padicVal_mul hq hp.pos hb'_pos] at hqle
        omega
      rw [ha', hb']
      exact Nat.mul_dvd_mul_left p hsub

/-- Prime power dividing `Nat.lcm x y` must divide `x` or `y`. -/
theorem prime_pow_dvd_lcm {p a x y : Nat} (hp : IsPrime p) (hx : 0 < x) (hy : 0 < y)
    (h : p ^ a ∣ Nat.lcm x y) : p ^ a ∣ x ∨ p ^ a ∣ y := by
  by_cases hx_dvd : p ^ a ∣ x
  · exact Or.inl hx_dvd
  · by_cases hy_dvd : p ^ a ∣ y
    · exact Or.inr hy_dvd
    · exfalso
      have hlt_x : padicVal p x < a := by
        have hna : ¬ (a ≤ padicVal p x) := fun hle =>
          hx_dvd ((pow_dvd_iff_le_padicVal hp.1 hx).mpr hle)
        omega
      have hlt_y : padicVal p y < a := by
        have hna : ¬ (a ≤ padicVal p y) := fun hle =>
          hy_dvd ((pow_dvd_iff_le_padicVal hp.1 hy).mpr hle)
        omega
      have hmin_dvd : p ^ (min (padicVal p x) (padicVal p y)) ∣ Nat.gcd x y := by
        apply Nat.dvd_gcd
        · exact (pow_dvd_iff_le_padicVal hp.1 hx).mpr (Nat.min_le_left _ _)
        · exact (pow_dvd_iff_le_padicVal hp.1 hy).mpr (Nat.min_le_right _ _)
      have hprod_dvd : p ^ (min (padicVal p x) (padicVal p y) + a) ∣ x * y := by
        rw [← Nat.gcd_mul_lcm x y, Nat.pow_add]
        exact Nat.mul_dvd_mul hmin_dvd h
      have hle := (pow_dvd_iff_le_padicVal hp.1 (Nat.mul_pos hx hy)).mp hprod_dvd
      rw [padicVal_mul hp hx hy] at hle
      omega

/-! ## Section 2: `lcmBlock`, `lcm0`, `prodBlock` & Master Obstruction Lemmas (Lemmas 1–3b) -/

/-- `lcmBlock m k := lcm(m + 1, m + 2, ..., m + k)`. -/
def lcmBlock (m : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.lcm (lcmBlock m k) (m + k + 1)

/-- `lcm0 k := lcm(1, 2, ..., k)`. -/
abbrev lcm0 (k : Nat) : Nat := lcmBlock 0 k

/-- `prodBlock m k := (m + 1) * (m + 2) * ... * (m + k)`. -/
def prodBlock (m : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prodBlock m k * (m + k + 1)

theorem lcmBlock_pos (m k : Nat) : 0 < lcmBlock m k := by
  induction k with
  | zero => simp [lcmBlock]
  | succ k ih =>
    unfold lcmBlock
    have h1 : 0 < lcmBlock m k * (m + k + 1) := Nat.mul_pos ih (Nat.succ_pos _)
    have h2 : Nat.gcd (lcmBlock m k) (m + k + 1) * Nat.lcm (lcmBlock m k) (m + k + 1) =
        lcmBlock m k * (m + k + 1) := Nat.gcd_mul_lcm _ _
    cases h : Nat.lcm (lcmBlock m k) (m + k + 1) with
    | zero => rw [h, Nat.mul_zero] at h2; omega
    | succ _ => exact Nat.succ_pos _

theorem prodBlock_pos (m k : Nat) : 0 < prodBlock m k := by
  induction k with
  | zero => simp [prodBlock]
  | succ k ih => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem dvd_lcmBlock {m k i : Nat} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (m + i) ∣ lcmBlock m k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold lcmBlock
    by_cases h : i = k + 1
    · subst h; exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem lcmBlock_dvd {m k M : Nat} (h : ∀ i, 1 ≤ i → i ≤ k → (m + i) ∣ M) :
    lcmBlock m k ∣ M := by
  induction k with
  | zero => exact Nat.one_dvd M
  | succ k ih =>
    unfold lcmBlock
    apply Nat.lcm_dvd
    · exact ih (fun i h1 h2 => h i h1 (by omega))
    · exact h (k + 1) (by omega) (Nat.le_refl _)

theorem prime_pow_dvd_lcmBlock_iff {p a m k : Nat} (hp : IsPrime p) (ha : 1 ≤ a) :
    p ^ a ∣ lcmBlock m k ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ p ^ a ∣ (m + i) := by
  constructor
  · induction k with
    | zero =>
      intro h
      simp [lcmBlock] at h
      have hge : 2 ≤ p ^ a := by
        calc 2 ≤ p := hp.1
        _ = p ^ 1 := (Nat.pow_one p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
      omega
    | succ k ih =>
      intro h
      unfold lcmBlock at h
      rcases prime_pow_dvd_lcm hp (lcmBlock_pos m k) (Nat.succ_pos _) h with h1 | h2
      · rcases ih h1 with ⟨i, hi1, hik, hd⟩
        exact ⟨i, hi1, by omega, hd⟩
      · exact ⟨k + 1, by omega, Nat.le_refl _, h2⟩
  · rintro ⟨i, hi1, hik, hd⟩
    exact Nat.dvd_trans hd (dvd_lcmBlock hi1 hik)

/-- **Lemma 3b (Master Large Prime-Power Obstruction):**
    If some `m + i` (`1 ≤ i ≤ k`) is divisible by a prime power `p ^ a > n + k`,
    then `lcmBlock m k ≠ lcmBlock n k`. -/
theorem erdos677_of_large_prime_pow_dvd {k m n i p a : Nat}
    (hp : IsPrime p) (ha : 1 ≤ a)
    (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hgt : n + k < p ^ a)
    (hdvd : p ^ a ∣ m + i) :
    lcmBlock m k ≠ lcmBlock n k := by
  intro heq
  have hm : p ^ a ∣ lcmBlock m k := Nat.dvd_trans hdvd (dvd_lcmBlock hi1 hik)
  rw [heq] at hm
  rcases (prime_pow_dvd_lcmBlock_iff hp ha).mp hm with ⟨j, hj1, hjk, hdj⟩
  have hle : p ^ a ≤ n + j := Nat.le_of_dvd (by omega) hdj
  omega

/-- **Lemma 3 (Large Prime Factor `> n + k`):**
    If some `m + i` (`1 ≤ i ≤ k`) has a prime divisor `p > n + k`,
    then `lcmBlock m k ≠ lcmBlock n k`. -/
theorem erdos677_of_large_prime_dvd {k m n i p : Nat}
    (hp : IsPrime p) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hgt : n + k < p) (hdvd : p ∣ m + i) :
    lcmBlock m k ≠ lcmBlock n k := by
  apply erdos677_of_large_prime_pow_dvd hp (Nat.le_refl 1) hi1 hik
  · simpa using hgt
  · simpa using hdvd

/-- **Lemma 2 (Prime Power `p^a ∈ (m, m + k]` with `p^a > n + k`):**
    If `m < p ^ a ≤ m + k` and `n + k < p ^ a`, then `lcmBlock m k ≠ lcmBlock n k`. -/
theorem erdos677_of_prime_pow_in_interval {k m n p a : Nat}
    (hp : IsPrime p) (ha : 1 ≤ a)
    (h1 : m < p ^ a) (h2 : p ^ a ≤ m + k) (hgt : n + k < p ^ a) :
    lcmBlock m k ≠ lcmBlock n k := by
  apply erdos677_of_large_prime_pow_dvd (i := p ^ a - m) hp ha (by omega) (by omega) hgt
  have : m + (p ^ a - m) = p ^ a := by omega
  rw [this]
  exact Nat.dvd_refl _

/-- **Lemma 1 (Prime in `(m, m + k]`):**
    If there exists a prime `p` with `m < p ≤ m + k`, then `lcmBlock m k ≠ lcmBlock n k`
    for ALL `n` with `n + k ≤ m`. -/
theorem erdos677_of_prime_in_interval {k m n p : Nat}
    (hp : IsPrime p) (hsep : n + k ≤ m)
    (h1 : m < p) (h2 : p ≤ m + k) :
    lcmBlock m k ≠ lcmBlock n k := by
  apply erdos677_of_prime_pow_in_interval (a := 1) hp (Nat.le_refl 1)
  · simpa using h1
  · simpa using h2
  · simpa using (by omega : n + k < p)

/-! ## Section 3: Legendre Counting & Exact Smooth-Part / Product Ratio Bound (Lemma 4) -/

/-- Sum `f 1 + f 2 + ... + f N`. -/
def sum1 (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sum1 f N + f (N + 1)

theorem sum1_le_sum1 {f g : Nat → Nat} {N : Nat}
    (h : ∀ t, 1 ≤ t → t ≤ N → f t ≤ g t) :
    sum1 f N ≤ sum1 g N := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ N ih =>
    unfold sum1
    exact Nat.add_le_add (ih (fun t h1 h2 => h t h1 (by omega))) (h (N + 1) (by omega) (Nat.le_refl _))

theorem sum1_add (f g : Nat → Nat) (N : Nat) :
    sum1 (fun t => f t + g t) N = sum1 f N + sum1 g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold sum1; rw [ih]; omega

theorem le_pow_of_two_le {p : Nat} (hp : 2 ≤ p) : ∀ k, k ≤ p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul_left (p ^ k) hp
    have h2 : 1 ≤ p ^ k := Nat.pow_pos (by omega)
    omega

/-- Indicator function `1` if `d ∣ x`, else `0`. -/
def indDvd (d x : Nat) : Nat := if d ∣ x then 1 else 0

theorem padicVal_eq_sum1_indDvd {p x N : Nat} (hp : IsPrime p) (hx : 0 < x) (hxN : x ≤ N) :
    padicVal p x = sum1 (fun t => indDvd (p ^ t) x) N := by
  have hle_val : padicVal p x ≤ N := by
    have hpow : p ^ padicVal p x ≤ x :=
      Nat.le_of_dvd hx (pow_padicVal_dvd_and_not_succ x p hp.1 hx).1
    exact Nat.le_trans (le_pow_of_two_le hp.1 _) (Nat.le_trans hpow hxN)
  have hgen : ∀ M, sum1 (fun t => indDvd (p ^ t) x) M = min M (padicVal p x) := by
    intro M
    induction M with
    | zero => simp [sum1]
    | succ M ih =>
      unfold sum1
      rw [ih]
      unfold indDvd
      by_cases h : M + 1 ≤ padicVal p x
      · have hd : p ^ (M + 1) ∣ x := (pow_dvd_iff_le_padicVal hp.1 hx).mpr h
        simp only [hd, ↓reduceIte]; omega
      · have hnd : ¬ (p ^ (M + 1) ∣ x) := fun hd => h ((pow_dvd_iff_le_padicVal hp.1 hx).mp hd)
        simp only [hnd, ↓reduceIte]; omega
  rw [hgen N]
  omega

/-- Number of multiples of `d` in `(m, m + k]`, defined recursively. -/
def countMultiples (d m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countMultiples d m k + indDvd d (m + k + 1)

theorem div_succ_eq_div_add_indDvd (d n : Nat) (hd : 0 < d) :
    (n + 1) / d = n / d + indDvd d (n + 1) := by
  unfold indDvd
  by_cases hdvd : d ∣ (n + 1)
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      cases q with
      | zero => simp at hq
      | succ _ => exact Nat.succ_pos _
    have h1 : (n + 1) / d = q := by rw [hq]; exact Nat.mul_div_right q hd
    have h2 : n / d = q - 1 := by
      have hsub : n = d * (q - 1) + (d - 1) := by
        have : d * q = d * (q - 1) + d := by
          cases q with
          | zero => omega
          | succ q' => simp [Nat.mul_succ]
        omega
      rw [hsub, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [h1, h2]; omega
  · simp only [hdvd, ↓reduceIte, Nat.add_zero]
    have hmod : (n + 1) % d ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
    have hrem : n % d + 1 < d := by
      have hlt : n % d < d := Nat.mod_lt _ hd
      by_cases heq : n % d + 1 = d
      · exfalso
        have hdecomp0 : n + 1 = d * (n / d + 1) := by
          have := Nat.div_add_mod n d
          rw [Nat.mul_succ]; omega
        apply hmod
        rw [hdecomp0]; exact Nat.mul_mod_right d _
      · omega
    have hdecomp : n + 1 = d * (n / d) + (n % d + 1) := by
      have := Nat.div_add_mod n d; omega
    rw [hdecomp, Nat.mul_add_div hd, Nat.div_eq_of_lt hrem, Nat.add_zero]

theorem countMultiples_eq_div_sub (d m k : Nat) (hd : 0 < d) :
    countMultiples d m k = (m + k) / d - m / d := by
  induction k with
  | zero => simp [countMultiples]
  | succ k ih =>
    unfold countMultiples
    rw [ih]
    have hstep := div_succ_eq_div_add_indDvd d (m + k) hd
    have hle : m / d ≤ (m + k) / d := div_le_div_right_nat (by omega)
    have hassoc : m + (k + 1) = (m + k) + 1 := by omega
    rw [hassoc, hstep]
    omega

/-- `padicVal p (prodBlock m k) = sum1 (fun t => (m + k) / p^t - m / p^t) N` for `m + k ≤ N`. -/
theorem padicVal_prodBlock_eq_sum1 {p m k N : Nat} (hp : IsPrime p) (hN : m + k ≤ N) :
    padicVal p (prodBlock m k) = sum1 (fun t => (m + k) / p ^ t - m / p ^ t) N := by
  induction k with
  | zero =>
    have hv : padicVal p (prodBlock m 0) = 0 := by
      unfold prodBlock
      exact padicVal_eq_zero_of_not_dvd hp.1 (fun h => hp.ne_one (Nat.eq_one_of_dvd_one h))
    rw [hv]
    have hzero : ∀ M, sum1 (fun t => (m + 0) / p ^ t - m / p ^ t) M = 0 := by
      intro M
      induction M with
      | zero => rfl
      | succ M ih => unfold sum1; rw [ih]; simp
    rw [hzero N]
  | succ k ih =>
    unfold prodBlock
    rw [padicVal_mul hp (prodBlock_pos m k) (Nat.succ_pos _)]
    rw [ih (by omega), padicVal_eq_sum1_indDvd (N := N) hp (Nat.succ_pos _) (by omega)]
    rw [← sum1_add]
    have hstep : ∀ M,
        sum1 (fun t => ((m + k) / p ^ t - m / p ^ t) + indDvd (p ^ t) (m + k + 1)) M =
        sum1 (fun t => (m + (k + 1)) / p ^ t - m / p ^ t) M := by
      intro M
      induction M with
      | zero => rfl
      | succ M ihM =>
        unfold sum1
        rw [ihM]
        congr 1
        have hd : 0 < p ^ (M + 1) := Nat.pow_pos hp.pos
        have h1 := countMultiples_eq_div_sub (p ^ (M + 1)) m (k + 1) hd
        have h2 := countMultiples_eq_div_sub (p ^ (M + 1)) m k hd
        unfold countMultiples at h1
        rw [h2] at h1
        exact h1
    exact hstep N

/-- Exact `padicVal` of `lcm0 k`: equals `sum1 (fun t => if p^t ≤ k then 1 else 0) N` for `k ≤ N`. -/
theorem padicVal_lcm0_eq_sum1 {p k N : Nat} (hp : IsPrime p) (hkN : k ≤ N) :
    padicVal p (lcm0 k) = sum1 (fun t => if p ^ t ≤ k then 1 else 0) N := by
  have hgen : ∀ M, sum1 (fun t => if p ^ t ≤ k then 1 else 0) M = min M (padicVal p (lcm0 k)) := by
    intro M
    induction M with
    | zero => simp [sum1]
    | succ M ih =>
      unfold sum1
      rw [ih]
      have hiff : p ^ (M + 1) ≤ k ↔ M + 1 ≤ padicVal p (lcm0 k) := by
        rw [← pow_dvd_iff_le_padicVal hp.1 (lcmBlock_pos 0 k)]
        rw [prime_pow_dvd_lcmBlock_iff hp (by omega)]
        constructor
        · intro hle
          exact ⟨p ^ (M + 1), Nat.pow_pos hp.pos, hle, by simp [Nat.dvd_refl]⟩
        · rintro ⟨i, hi1, hik, hd⟩
          have : p ^ (M + 1) ≤ 0 + i := Nat.le_of_dvd (by omega) hd
          omega
      by_cases h : p ^ (M + 1) ≤ k
      · have h' := hiff.mp h
        simp only [h, ↓reduceIte]; omega
      · have h' : ¬ (M + 1 ≤ padicVal p (lcm0 k)) := fun hm => h (hiff.mpr hm)
        simp only [h, ↓reduceIte]; omega
  rw [hgen N]
  have hle_val : padicVal p (lcm0 k) ≤ N := by
    by_cases hk0 : k = 0
    · subst hk0
      have : padicVal p (lcm0 0) = 0 :=
        padicVal_eq_zero_of_not_dvd hp.1 (fun h => hp.ne_one (Nat.eq_one_of_dvd_one h))
      omega
    · have hpow : p ^ padicVal p (lcm0 k) ≤ k := by
        cases hv : padicVal p (lcm0 k) with
        | zero => simp; omega
        | succ v =>
          have hd : p ^ (v + 1) ∣ lcm0 k := by
            rw [pow_dvd_iff_le_padicVal hp.1 (lcmBlock_pos 0 k), hv]
            exact Nat.le_refl _
          rcases (prime_pow_dvd_lcmBlock_iff hp (by omega)).mp hd with ⟨i, hi1, hik, hdi⟩
          have : p ^ (v + 1) ≤ 0 + i := Nat.le_of_dvd (by omega) hdi
          omega
      exact Nat.le_trans (le_pow_of_two_le hp.1 _) (Nat.le_trans hpow hkN)
  omega

/-- **Lemma 4a (Exact Erdős–Selfridge Smooth-Part Product Divisibility):**
    If `lcmBlock m k = lcmBlock n k`, then
      `prodBlock m k ∣ lcm0 k * prodBlock n k`. -/
theorem prodBlock_dvd_lcm0_mul_prodBlock {k m n : Nat}
    (heq : lcmBlock m k = lcmBlock n k) :
    prodBlock m k ∣ lcm0 k * prodBlock n k := by
  apply dvd_of_forall_padicVal_le _ _ (prodBlock_pos m k)
    (Nat.mul_pos (lcmBlock_pos 0 k) (prodBlock_pos n k))
  intro p hp
  let N := max (m + k) (n + k)
  rw [padicVal_mul hp (lcmBlock_pos 0 k) (prodBlock_pos n k)]
  rw [padicVal_prodBlock_eq_sum1 hp (Nat.le_max_left _ _)]
  rw [padicVal_lcm0_eq_sum1 hp (Nat.le_trans (by omega : k ≤ m + k) (Nat.le_max_left _ _))]
  rw [padicVal_prodBlock_eq_sum1 hp (Nat.le_max_right _ _)]
  rw [← sum1_add]
  apply sum1_le_sum1
  intro t ht1 _
  have hd : 0 < p ^ t := Nat.pow_pos hp.pos
  by_cases hdk : p ^ t ≤ k
  · simp only [hdk, ↓reduceIte]
    have h1 : (m + k) / p ^ t - m / p ^ t ≤ k / p ^ t + 1 := by
      have hm := Nat.div_add_mod m (p ^ t)
      have hk := Nat.div_add_mod k (p ^ t)
      have hmk := Nat.mul_div_le (m + k) (p ^ t)
      have hrm : m % p ^ t < p ^ t := Nat.mod_lt m hd
      have hrk : k % p ^ t < p ^ t := Nat.mod_lt k hd
      have hmul : p ^ t * ((m + k) / p ^ t) < p ^ t * (m / p ^ t + k / p ^ t + 2) := by
        calc p ^ t * ((m + k) / p ^ t) ≤ m + k := hmk
          _ = (p ^ t * (m / p ^ t) + m % p ^ t) + (p ^ t * (k / p ^ t) + k % p ^ t) := by rw [hm, hk]
          _ < (p ^ t * (m / p ^ t) + p ^ t) + (p ^ t * (k / p ^ t) + p ^ t) := by omega
          _ = p ^ t * (m / p ^ t + k / p ^ t + 2) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_two]; omega
      have hlt : (m + k) / p ^ t < m / p ^ t + k / p ^ t + 2 := Nat.lt_of_mul_lt_mul_left hmul
      exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm (k / p ^ t + 1)]; exact Nat.le_of_lt_succ hlt)
    have h2 : k / p ^ t ≤ (n + k) / p ^ t - n / p ^ t := by
      have hn := Nat.div_add_mod n (p ^ t)
      have hk := Nat.div_add_mod k (p ^ t)
      have hnk := Nat.div_add_mod (n + k) (p ^ t)
      have hrnk : (n + k) % p ^ t < p ^ t := Nat.mod_lt (n + k) hd
      have hmul : p ^ t * (n / p ^ t + k / p ^ t) ≤ p ^ t * ((n + k) / p ^ t) + (n + k) % p ^ t := by
        have h1' : p ^ t * (n / p ^ t) ≤ n := Nat.mul_div_le n (p ^ t)
        have h2' : p ^ t * (k / p ^ t) ≤ k := Nat.mul_div_le k (p ^ t)
        rw [Nat.mul_add]; omega
      have hle : n / p ^ t + k / p ^ t ≤ (n + k) / p ^ t := by
        by_cases h : n / p ^ t + k / p ^ t ≤ (n + k) / p ^ t
        · exact h
        · exfalso
          have h1' : (n + k) / p ^ t + 1 ≤ n / p ^ t + k / p ^ t := by omega
          have h2' : p ^ t * ((n + k) / p ^ t + 1) ≤ p ^ t * (n / p ^ t + k / p ^ t) :=
            Nat.mul_le_mul_left (p ^ t) h1'
          rw [Nat.mul_succ] at h2'
          omega
      omega
    omega
  · simp only [hdk, ↓reduceIte, Nat.zero_add]
    have hle1 : (m + k) / p ^ t - m / p ^ t ≤ 1 := by
      have hm := Nat.div_add_mod m (p ^ t)
      have hmk := Nat.mul_div_le (m + k) (p ^ t)
      have hrm : m % p ^ t < p ^ t := Nat.mod_lt m hd
      have hmul : p ^ t * ((m + k) / p ^ t) < p ^ t * (m / p ^ t + 2) := by
        calc p ^ t * ((m + k) / p ^ t) ≤ m + k := hmk
          _ = (p ^ t * (m / p ^ t) + m % p ^ t) + k := by rw [hm]
          _ < p ^ t * (m / p ^ t) + p ^ t + p ^ t := by omega
          _ = p ^ t * (m / p ^ t + 2) := by rw [Nat.mul_add, Nat.mul_two]; omega
      have hlt : (m + k) / p ^ t < m / p ^ t + 2 := Nat.lt_of_mul_lt_mul_left hmul
      omega
    by_cases hpos : (m + k) / p ^ t - m / p ^ t = 0
    · omega
    · have heq1 : (m + k) / p ^ t - m / p ^ t = 1 := by omega
      have hfold_m := countMultiples_eq_div_sub (p ^ t) m k hd
      have hex_m : ∃ i, 1 ≤ i ∧ i ≤ k ∧ p ^ t ∣ (m + i) := by
        apply Classical.byContradiction
        intro hno
        have hzero : ∀ r, r ≤ k → countMultiples (p ^ t) m r = 0 := by
          intro r hr
          induction r with
          | zero => rfl
          | succ r ihr =>
            unfold countMultiples
            rw [ihr (by omega)]
            have hnd : ¬ (p ^ t ∣ (m + (r + 1))) := fun hdvd => hno ⟨r + 1, by omega, hr, hdvd⟩
            unfold indDvd
            have hnd' : ¬ (p ^ t ∣ (m + r + 1)) := by simpa [Nat.add_assoc] using hnd
            simp [hnd']
        have := hzero k (Nat.le_refl k)
        omega
      have hdvd_m : p ^ t ∣ lcmBlock m k := (prime_pow_dvd_lcmBlock_iff hp ht1).mpr hex_m
      rw [heq] at hdvd_m
      rcases (prime_pow_dvd_lcmBlock_iff hp ht1).mp hdvd_m with ⟨j, hj1, hjk, hdj⟩
      have hge1 : 1 ≤ (n + k) / p ^ t - n / p ^ t := by
        rcases hdj with ⟨q, hq⟩
        have h1 : n / p ^ t < q := by
          have : p ^ t * (n / p ^ t) ≤ n := Nat.mul_div_le n (p ^ t)
          have : p ^ t * (n / p ^ t) < p ^ t * q := by omega
          exact Nat.lt_of_mul_lt_mul_left this
        have h2 : q ≤ (n + k) / p ^ t := by
          have : p ^ t * q ≤ n + k := by omega
          have : p ^ t * q / p ^ t ≤ (n + k) / p ^ t := div_le_div_right_nat this
          rwa [Nat.mul_div_right q hd] at this
        omega
      omega

/-- Monotonicity of `prodBlock`: for `n ≤ m`, `(m + k)^k * prodBlock n k ≤ (n + k)^k * prodBlock m k`. -/
theorem pow_mul_prodBlock_le {m n k : Nat} (hnm : n ≤ m) :
    (m + k) ^ k * prodBlock n k ≤ (n + k) ^ k * prodBlock m k := by
  have hgen : ∀ r, r ≤ k → (m + k) ^ r * prodBlock n r ≤ (n + k) ^ r * prodBlock m r := by
    intro r
    induction r with
    | zero => intro _; simp [prodBlock]
    | succ r ih =>
      intro hr
      unfold prodBlock
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 := ih (by omega)
      have h2 : (m + k) * (n + r + 1) ≤ (n + k) * (m + r + 1) := by
        have hm_eq : m = n + (m - n) := by omega
        have hk_eq : k = (r + 1) + (k - (r + 1)) := by omega
        -- Direct algebraic check using `m = n + d` and `k = (r + 1) + e`
        let d := m - n
        let e := k - (r + 1)
        have hL : (m + k) * (n + r + 1) = (n + d + k) * (n + (r + 1)) := by
          have : m + k = n + d + k := by omega
          have : n + r + 1 = n + (r + 1) := by omega
          rw [‹m + k = n + d + k›, ‹n + r + 1 = n + (r + 1)›]
        have hR : (n + k) * (m + r + 1) = (n + k) * (n + d + (r + 1)) := by
          have : m + r + 1 = n + d + (r + 1) := by omega
          rw [this]
        rw [hL, hR]
        -- `(n + d + k) * (n + (r+1)) = (n + k)*(n + (r+1)) + d*(n + (r+1))`
        -- `(n + k) * (n + d + (r+1)) = (n + k)*(n + (r+1)) + d*(n + k)`
        have hL2 : (n + d + k) * (n + (r + 1)) = (n + k) * (n + (r + 1)) + d * (n + (r + 1)) := by
          have : n + d + k = (n + k) + d := by omega
          rw [this, Nat.add_mul]
        have hR2 : (n + k) * (n + d + (r + 1)) = (n + k) * (n + (r + 1)) + (n + k) * d := by
          have : n + d + (r + 1) = (n + (r + 1)) + d := by omega
          rw [this, Nat.mul_add]
        rw [hL2, hR2, Nat.mul_comm (n + k) d]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega)) _
      calc (m + k) ^ r * (m + k) * (prodBlock n r * (n + r + 1))
          = ((m + k) ^ r * prodBlock n r) * ((m + k) * (n + r + 1)) := by ac_rfl
        _ ≤ ((n + k) ^ r * prodBlock m r) * ((n + k) * (m + r + 1)) := Nat.mul_le_mul h1 h2
        _ = (n + k) ^ r * (n + k) * (prodBlock m r * (m + r + 1)) := by ac_rfl
  exact hgen k (Nat.le_refl k)

/-- **Lemma 4b (Exact Power-Ratio Bound):**
    If `lcmBlock m k = lcmBlock n k` and `n ≤ m`, then
      `(m + k) ^ k ≤ lcm0 k * (n + k) ^ k`. -/
theorem pow_ratio_le_lcm0 {k m n : Nat} (hnm : n ≤ m)
    (heq : lcmBlock m k = lcmBlock n k) :
    (m + k) ^ k ≤ lcm0 k * (n + k) ^ k := by
  have hdvd := prodBlock_dvd_lcm0_mul_prodBlock heq
  have hle_prod : prodBlock m k ≤ lcm0 k * prodBlock n k :=
    Nat.le_of_dvd (Nat.mul_pos (lcmBlock_pos 0 k) (prodBlock_pos n k)) hdvd
  have h1 := pow_mul_prodBlock_le (k := k) hnm
  have h2 : (m + k) ^ k * prodBlock n k ≤ (lcm0 k * (n + k) ^ k) * prodBlock n k := by
    calc (m + k) ^ k * prodBlock n k
        ≤ (n + k) ^ k * prodBlock m k := h1
      _ ≤ (n + k) ^ k * (lcm0 k * prodBlock n k) := Nat.mul_le_mul_left _ hle_prod
      _ = (lcm0 k * (n + k) ^ k) * prodBlock n k := by ac_rfl
  exact le_of_mul_le_mul_right_pos h2 (prodBlock_pos n k)

/-! ## Section 4: Hanson's Theorem `lcm0 n < 3 ^ n` & Exact Ratio Bound `m + k < 3 * (n + k)` -/

/-- Factorial `fact n = n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => simp [fact]
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem fact_eq_prodBlock_zero (n : Nat) : fact n = prodBlock 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold fact prodBlock
    rw [ih, Nat.zero_add, Nat.mul_comm]

theorem padicVal_fact_eq_sum1 {p n N : Nat} (hp : IsPrime p) (hnN : n ≤ N) :
    padicVal p (fact n) = sum1 (fun t => n / p ^ t) N := by
  rw [fact_eq_prodBlock_zero]
  have h := padicVal_prodBlock_eq_sum1 (m := 0) (k := n) (N := N) hp (by omega)
  rw [h]
  have hzero : ∀ M, sum1 (fun t => (0 + n) / p ^ t - 0 / p ^ t) M = sum1 (fun t => n / p ^ t) M := by
    intro M
    induction M with
    | zero => rfl
    | succ M ih =>
      unfold sum1
      rw [ih]
      simp
  exact hzero N

theorem prodBlock_mul_fact (s r : Nat) : prodBlock s r * fact s = fact (s + r) := by
  induction r with
  | zero => simp [prodBlock]
  | succ r ih =>
    unfold prodBlock
    have hassoc : s + (r + 1) = (s + r) + 1 := by omega
    rw [hassoc]
    calc prodBlock s r * (s + r + 1) * fact s
        = (s + r + 1) * (prodBlock s r * fact s) := by ac_rfl
      _ = (s + r + 1) * fact (s + r) := by rw [ih]
      _ = fact ((s + r) + 1) := rfl

theorem prodBlock_le_pow (s r : Nat) : prodBlock s r ≤ (s + r) ^ r := by
  have hgen : ∀ j, j ≤ r → prodBlock s j ≤ (s + r) ^ j := by
    intro j
    induction j with
    | zero => intro _; simp [prodBlock]
    | succ j ih =>
      intro hj
      unfold prodBlock
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul (ih (by omega)) (by omega)
  exact hgen r (Nat.le_refl r)

/-- Binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold choose
    have hzero : ∀ m k, m < k → choose m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
      | succ m ihm =>
        intro k hk
        cases k with
        | zero => omega
        | succ k' => unfold choose; rw [ihm k' (by omega), ihm (k' + 1) (by omega)]
    rw [ih, hzero n (n + 1) (by omega)]

theorem choose_mul_fact_mul_fact : ∀ n k, k ≤ n →
    choose n k * fact k * fact (n - k) = fact n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp [choose, fact]
    | succ k' =>
      by_cases hkn : k' = n
      · subst hkn
        rw [choose_self, Nat.sub_self]
        simp [fact]
      · have hk_lt : k' + 1 ≤ n := by omega
        unfold choose
        have h1 := ih k' (by omega)
        have h2 := ih (k' + 1) hk_lt
        have hsub1 : n + 1 - (k' + 1) = n - k' := by omega
        have hsub2 : n - k' = (n - (k' + 1)) + 1 := by omega
        rw [hsub1]
        have hf1 : fact (k' + 1) = (k' + 1) * fact k' := rfl
        have hf2 : fact (n - k') = (n - k') * fact (n - (k' + 1)) := by
          conv => lhs; rw [hsub2]
          change (n - (k' + 1) + 1) * fact (n - (k' + 1)) = (n - k') * fact (n - (k' + 1))
          rw [← hsub2]
        have hL1 : choose n k' * fact (k' + 1) * fact (n - k') = (k' + 1) * fact n := by
          calc choose n k' * fact (k' + 1) * fact (n - k')
              = (k' + 1) * (choose n k' * fact k' * fact (n - k')) := by rw [hf1]; ac_rfl
            _ = (k' + 1) * fact n := by rw [h1]
        have hL2 : choose n (k' + 1) * fact (k' + 1) * fact (n - k') = (n - k') * fact n := by
          calc choose n (k' + 1) * fact (k' + 1) * fact (n - k')
              = (n - k') * (choose n (k' + 1) * fact (k' + 1) * fact (n - (k' + 1))) := by
                rw [hf2]; ac_rfl
            _ = (n - k') * fact n := by rw [h2]
        rw [Nat.add_mul, Nat.add_mul, hL1, hL2, ← Nat.add_mul]
        have hsum : k' + 1 + (n - k') = n + 1 := by omega
        rw [hsum]
        rfl

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  have heq := choose_mul_fact_mul_fact n k h
  have hf := fact_pos n
  cases hc : choose n k with
  | zero => rw [hc, Nat.zero_mul, Nat.zero_mul] at heq; omega
  | succ _ => exact Nat.succ_pos _

/-- Elementary binomial upper bound: `choose n k * x^k * y^(n-k) ≤ (x + y)^n`. -/
theorem choose_mul_pow_le : ∀ n k x y, k ≤ n →
    choose n k * x ^ k * y ^ (n - k) ≤ (x + y) ^ n := by
  intro n
  induction n with
  | zero =>
    intro k x y hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [choose]
  | succ n ih =>
    intro k x y hk
    cases k with
    | zero =>
      simp only [choose, Nat.one_mul, Nat.pow_zero, Nat.sub_zero]
      exact Nat.pow_le_pow_left (by omega) (n + 1)
    | succ k' =>
      by_cases hkn : k' = n
      · subst hkn
        rw [choose_self, Nat.sub_self, Nat.one_mul, Nat.pow_zero, Nat.mul_one]
        exact Nat.pow_le_pow_left (by omega) (k' + 1)
      · unfold choose
        have h1 := ih k' x y (by omega)
        have h2 := ih (k' + 1) x y (by omega)
        have hsub1 : n + 1 - (k' + 1) = n - k' := by omega
        have hsub2 : n - k' = (n - (k' + 1)) + 1 := by omega
        rw [hsub1, Nat.add_mul, Nat.add_mul]
        have hA : choose n k' * x ^ (k' + 1) * y ^ (n - k') ≤ x * (x + y) ^ n := by
          calc choose n k' * x ^ (k' + 1) * y ^ (n - k')
              = x * (choose n k' * x ^ k' * y ^ (n - k')) := by rw [Nat.pow_succ]; ac_rfl
            _ ≤ x * (x + y) ^ n := Nat.mul_le_mul_left x h1
        have hB : choose n (k' + 1) * x ^ (k' + 1) * y ^ (n - k') ≤ y * (x + y) ^ n := by
          calc choose n (k' + 1) * x ^ (k' + 1) * y ^ (n - k')
              = y * (choose n (k' + 1) * x ^ (k' + 1) * y ^ (n - (k' + 1))) := by
                rw [hsub2, Nat.pow_succ y]; ac_rfl
            _ ≤ y * (x + y) ^ n := Nat.mul_le_mul_left y h2
        calc choose n k' * x ^ (k' + 1) * y ^ (n - k') +
              choose n (k' + 1) * x ^ (k' + 1) * y ^ (n - k')
            ≤ x * (x + y) ^ n + y * (x + y) ^ n := Nat.add_le_add hA hB
          _ = (x + y) * (x + y) ^ n := (Nat.add_mul x y _).symm
          _ = (x + y) ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- 5-term Sylvester multinomial coefficient. -/
def multinom5 (k1 k2 k3 k4 k5 : Nat) : Nat :=
  let s45 := k4 + k5
  let s345 := k3 + s45
  let s2345 := k2 + s345
  let s := k1 + s2345
  choose s k1 * choose s2345 k2 * choose s345 k3 * choose s45 k4

theorem multinom5_mul_facts (k1 k2 k3 k4 k5 : Nat) :
    multinom5 k1 k2 k3 k4 k5 * (fact k1 * fact k2 * fact k3 * fact k4 * fact k5) =
    fact (k1 + k2 + k3 + k4 + k5) := by
  unfold multinom5
  have h1 := choose_mul_fact_mul_fact (k1 + (k2 + (k3 + (k4 + k5)))) k1 (by omega)
  have h2 := choose_mul_fact_mul_fact (k2 + (k3 + (k4 + k5))) k2 (by omega)
  have h3 := choose_mul_fact_mul_fact (k3 + (k4 + k5)) k3 (by omega)
  have h4 := choose_mul_fact_mul_fact (k4 + k5) k4 (by omega)
  have hs1 : k1 + (k2 + (k3 + (k4 + k5))) - k1 = k2 + (k3 + (k4 + k5)) := by omega
  have hs2 : k2 + (k3 + (k4 + k5)) - k2 = k3 + (k4 + k5) := by omega
  have hs3 : k3 + (k4 + k5) - k3 = k4 + k5 := by omega
  have hs4 : k4 + k5 - k4 = k5 := by omega
  rw [hs1] at h1; rw [hs2] at h2; rw [hs3] at h3; rw [hs4] at h4
  have hsum : k1 + (k2 + (k3 + (k4 + k5))) = k1 + k2 + k3 + k4 + k5 := by omega
  calc choose (k1 + (k2 + (k3 + (k4 + k5)))) k1 * choose (k2 + (k3 + (k4 + k5))) k2 *
        choose (k3 + (k4 + k5)) k3 * choose (k4 + k5) k4 *
        (fact k1 * fact k2 * fact k3 * fact k4 * fact k5)
      = choose (k1 + (k2 + (k3 + (k4 + k5)))) k1 * fact k1 *
        (choose (k2 + (k3 + (k4 + k5))) k2 * fact k2 *
        (choose (k3 + (k4 + k5)) k3 * fact k3 *
        (choose (k4 + k5) k4 * fact k4 * fact k5))) := by ac_rfl
    _ = fact (k1 + (k2 + (k3 + (k4 + k5)))) := by rw [h4, h3, h2, h1]
    _ = fact (k1 + k2 + k3 + k4 + k5) := by rw [hsum]

theorem multinom5_pos (k1 k2 k3 k4 k5 : Nat) : 0 < multinom5 k1 k2 k3 k4 k5 := by
  have heq := multinom5_mul_facts k1 k2 k3 k4 k5
  have hf := fact_pos (k1 + k2 + k3 + k4 + k5)
  cases hm : multinom5 k1 k2 k3 k4 k5 with
  | zero => rw [hm, Nat.zero_mul] at heq; omega
  | succ _ => exact Nat.succ_pos _

/-- Pure-`Nat` upper bound on `multinom5` via 4 applications of `choose_mul_pow_le`:
    `multinom5 k1 k2 k3 k4 k5 ≤ 2^k1 * 3^k2 * 7^k3 * 43^k4 * 1806^k5`. -/
theorem multinom5_le_sylvester_pow (k1 k2 k3 k4 k5 : Nat) :
    multinom5 k1 k2 k3 k4 k5 ≤ 2 ^ k1 * 3 ^ k2 * 7 ^ k3 * 43 ^ k4 * 1806 ^ k5 := by
  let s45 := k4 + k5
  let s345 := k3 + s45
  let s2345 := k2 + s345
  let s := k1 + s2345
  have h4 : choose s45 k4 * 42 ^ k4 * 1 ^ k5 ≤ 43 ^ s45 := by
    have := choose_mul_pow_le s45 k4 42 1 (by omega)
    have hsub : s45 - k4 = k5 := by omega
    rw [hsub] at this; exact this
  have h3 : choose s345 k3 * 258 ^ k3 * 43 ^ s45 ≤ 301 ^ s345 := by
    have := choose_mul_pow_le s345 k3 258 43 (by omega)
    have hsub : s345 - k3 = s45 := by omega
    rw [hsub] at this; exact this
  have h2 : choose s2345 k2 * 602 ^ k2 * 301 ^ s345 ≤ 903 ^ s2345 := by
    have := choose_mul_pow_le s2345 k2 602 301 (by omega)
    have hsub : s2345 - k2 = s345 := by omega
    rw [hsub] at this; exact this
  have h1 : choose s k1 * 903 ^ k1 * 903 ^ s2345 ≤ 1806 ^ s := by
    have := choose_mul_pow_le s k1 903 903 (by omega)
    have hsub : s - k1 = s2345 := by omega
    rw [hsub] at this; exact this
  have hchain : multinom5 k1 k2 k3 k4 k5 * (903 ^ k1 * 602 ^ k2 * 258 ^ k3 * 42 ^ k4 * 1 ^ k5) ≤
      1806 ^ s := by
    unfold multinom5
    calc choose s k1 * choose s2345 k2 * choose s345 k3 * choose s45 k4 *
          (903 ^ k1 * 602 ^ k2 * 258 ^ k3 * 42 ^ k4 * 1 ^ k5)
        = (choose s k1 * 903 ^ k1) * ((choose s2345 k2 * 602 ^ k2) *
          ((choose s345 k3 * 258 ^ k3) * (choose s45 k4 * 42 ^ k4 * 1 ^ k5))) := by ac_rfl
      _ ≤ (choose s k1 * 903 ^ k1) * ((choose s2345 k2 * 602 ^ k2) *
          ((choose s345 k3 * 258 ^ k3) * 43 ^ s45)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4))
      _ = (choose s k1 * 903 ^ k1) * ((choose s2345 k2 * 602 ^ k2) *
          (choose s345 k3 * 258 ^ k3 * 43 ^ s45)) := by ac_rfl
      _ ≤ (choose s k1 * 903 ^ k1) * ((choose s2345 k2 * 602 ^ k2) * 301 ^ s345) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
      _ = (choose s k1 * 903 ^ k1) * (choose s2345 k2 * 602 ^ k2 * 301 ^ s345) := by ac_rfl
      _ ≤ (choose s k1 * 903 ^ k1) * 903 ^ s2345 := Nat.mul_le_mul_left _ h2
      _ = choose s k1 * 903 ^ k1 * 903 ^ s2345 := by ac_rfl
      _ ≤ 1806 ^ s := h1
  have hfactor : 1806 ^ s =
      (2 ^ k1 * 3 ^ k2 * 7 ^ k3 * 43 ^ k4 * 1806 ^ k5) *
      (903 ^ k1 * 602 ^ k2 * 258 ^ k3 * 42 ^ k4 * 1 ^ k5) := by
    have hs : s = k1 + (k2 + (k3 + (k4 + k5))) := rfl
    rw [hs, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add]
    have e1 : 1806 ^ k1 = 2 ^ k1 * 903 ^ k1 := by rw [← Nat.mul_pow]
    have e2 : 1806 ^ k2 = 3 ^ k2 * 602 ^ k2 := by rw [← Nat.mul_pow]
    have e3 : 1806 ^ k3 = 7 ^ k3 * 258 ^ k3 := by rw [← Nat.mul_pow]
    have e4 : 1806 ^ k4 = 43 ^ k4 * 42 ^ k4 := by rw [← Nat.mul_pow]
    rw [e1, e2, e3, e4]
    simp only [Nat.one_pow, Nat.mul_one]
    ac_rfl
  rw [hfactor] at hchain
  have hpos : 0 < 903 ^ k1 * 602 ^ k2 * 258 ^ k3 * 42 ^ k4 * 1 ^ k5 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega))
      (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  exact le_of_mul_le_mul_right_pos hchain hpos


theorem sylvester_div_sum_le (m : Nat) :
    m / 2 + m / 3 + m / 7 + m / 43 + m / 1806 ≤ m := by
  have h1 := Nat.mul_div_le m 2
  have h2 := Nat.mul_div_le m 3
  have h3 := Nat.mul_div_le m 7
  have h4 := Nat.mul_div_le m 43
  have h5 := Nat.mul_div_le m 1806
  generalize m / 2 = a1, m / 3 = a2, m / 7 = a3, m / 43 = a4, m / 1806 = a5 at *
  omega

theorem sylvester_div_sum_lt (m : Nat) (hm1 : 1 ≤ m) (hm2 : m < 1806) :
    m / 2 + m / 3 + m / 7 + m / 43 + m / 1806 + 1 ≤ m := by
  have h1 := Nat.mul_div_le m 2
  have h2 := Nat.mul_div_le m 3
  have h3 := Nat.mul_div_le m 7
  have h4 := Nat.mul_div_le m 43
  have h5 : m / 1806 = 0 := Nat.div_eq_of_lt hm2
  rw [h5]
  generalize m / 2 = a1, m / 3 = a2, m / 7 = a3, m / 43 = a4 at *
  omega

theorem sylvester_rem_le_four (n : Nat) :
    n - (n / 2 + n / 3 + n / 7 + n / 43 + n / 1806) ≤ 4 := by
  have h1 : n < 2 * (n / 2 + 1) := by
    have := Nat.div_add_mod n 2; have := Nat.mod_lt n (by omega : 0 < 2); omega
  have h2 : n < 3 * (n / 3 + 1) := by
    have := Nat.div_add_mod n 3; have := Nat.mod_lt n (by omega : 0 < 3); omega
  have h3 : n < 7 * (n / 7 + 1) := by
    have := Nat.div_add_mod n 7; have := Nat.mod_lt n (by omega : 0 < 7); omega
  have h4 : n < 43 * (n / 43 + 1) := by
    have := Nat.div_add_mod n 43; have := Nat.mod_lt n (by omega : 0 < 43); omega
  have h5 : n < 1806 * (n / 1806 + 1) := by
    have := Nat.div_add_mod n 1806; have := Nat.mod_lt n (by omega : 0 < 1806); omega
  generalize n / 2 = a1, n / 3 = a2, n / 7 = a3, n / 43 = a4, n / 1806 = a5 at *
  omega

/-- Key Sylvester divisibility lemma:
    `lcm0 n ∣ lcm0 (n / 1806) * (prodBlock S (n - S) * multinom5 k1 k2 k3 k4 k5)`. -/
theorem lcm0_dvd_sylvester_step (n : Nat) :
    let k1 := n / 2
    let k2 := n / 3
    let k3 := n / 7
    let k4 := n / 43
    let k5 := n / 1806
    let S := k1 + k2 + k3 + k4 + k5
    lcm0 n ∣ lcm0 k5 * (prodBlock S (n - S) * multinom5 k1 k2 k3 k4 k5) := by
  intro k1 k2 k3 k4 k5 S
  have hSle : S ≤ n := sylvester_div_sum_le n
  let M := prodBlock S (n - S) * multinom5 k1 k2 k3 k4 k5
  have hM_pos : 0 < M := Nat.mul_pos (prodBlock_pos S (n - S)) (multinom5_pos k1 k2 k3 k4 k5)
  have hM_eq : M * (fact k1 * fact k2 * fact k3 * fact k4 * fact k5) = fact n := by
    calc M * (fact k1 * fact k2 * fact k3 * fact k4 * fact k5)
        = prodBlock S (n - S) * (multinom5 k1 k2 k3 k4 k5 *
          (fact k1 * fact k2 * fact k3 * fact k4 * fact k5)) := by
            show (prodBlock S (n - S) * multinom5 k1 k2 k3 k4 k5) * _ = _
            ac_rfl
      _ = prodBlock S (n - S) * fact S := by rw [multinom5_mul_facts]
      _ = fact (S + (n - S)) := prodBlock_mul_fact S (n - S)
      _ = fact n := by rw [Nat.add_sub_cancel' hSle]
  apply dvd_of_forall_padicVal_le _ _ (lcmBlock_pos 0 n) (Nat.mul_pos (lcmBlock_pos 0 k5) hM_pos)
  intro p hp
  have hval_eq : padicVal p M + (padicVal p (fact k1) + padicVal p (fact k2) +
      padicVal p (fact k3) + padicVal p (fact k4) + padicVal p (fact k5)) = padicVal p (fact n) := by
    have h := congrArg (padicVal p) hM_eq
    rw [padicVal_mul hp hM_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos k1)
      (fact_pos k2)) (fact_pos k3)) (fact_pos k4)) (fact_pos k5))] at h
    rw [padicVal_mul hp (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos k1) (fact_pos k2))
      (fact_pos k3)) (fact_pos k4)) (fact_pos k5)] at h
    rw [padicVal_mul hp (Nat.mul_pos (Nat.mul_pos (fact_pos k1) (fact_pos k2)) (fact_pos k3)) (fact_pos k4)] at h
    rw [padicVal_mul hp (Nat.mul_pos (fact_pos k1) (fact_pos k2)) (fact_pos k3)] at h
    rw [padicVal_mul hp (fact_pos k1) (fact_pos k2)] at h
    exact h
  rw [padicVal_mul hp (lcmBlock_pos 0 k5) hM_pos]
  suffices hsum : padicVal p (lcm0 n) +
      (padicVal p (fact k1) + padicVal p (fact k2) + padicVal p (fact k3) +
       padicVal p (fact k4) + padicVal p (fact k5)) ≤
      padicVal p (lcm0 k5) + padicVal p (fact n) by
    conv at hsum => rhs; rw [← hval_eq, ← Nat.add_assoc]
    exact Nat.le_of_add_le_add_right hsum
  rw [padicVal_lcm0_eq_sum1 hp (Nat.le_refl n)]
  rw [padicVal_lcm0_eq_sum1 hp (Nat.div_le_self n 1806)]
  rw [padicVal_fact_eq_sum1 hp (Nat.le_refl n)]
  rw [padicVal_fact_eq_sum1 hp (Nat.div_le_self n 2)]
  rw [padicVal_fact_eq_sum1 hp (Nat.div_le_self n 3)]
  rw [padicVal_fact_eq_sum1 hp (Nat.div_le_self n 7)]
  rw [padicVal_fact_eq_sum1 hp (Nat.div_le_self n 43)]
  rw [padicVal_fact_eq_sum1 hp (Nat.div_le_self n 1806)]
  rw [← sum1_add, ← sum1_add, ← sum1_add, ← sum1_add, ← sum1_add, ← sum1_add]
  apply sum1_le_sum1
  intro t _ _
  have hd : 0 < p ^ t := Nat.pow_pos hp.pos
  have d1 : k1 / p ^ t = (n / p ^ t) / 2 := by
    show (n / 2) / p ^ t = (n / p ^ t) / 2
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  have d2 : k2 / p ^ t = (n / p ^ t) / 3 := by
    show (n / 3) / p ^ t = (n / p ^ t) / 3
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  have d3 : k3 / p ^ t = (n / p ^ t) / 7 := by
    show (n / 7) / p ^ t = (n / p ^ t) / 7
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  have d4 : k4 / p ^ t = (n / p ^ t) / 43 := by
    show (n / 43) / p ^ t = (n / p ^ t) / 43
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  have d5 : k5 / p ^ t = (n / p ^ t) / 1806 := by
    show (n / 1806) / p ^ t = (n / p ^ t) / 1806
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [d1, d2, d3, d4, d5]
  by_cases hle1 : p ^ t ≤ n
  · by_cases hle2 : p ^ t ≤ k5
    · simp only [hle1, hle2, ↓reduceIte]
      have hle := sylvester_div_sum_le (n / p ^ t)
      exact Nat.add_le_add_left hle 1
    · simp only [hle1, hle2, ↓reduceIte, Nat.zero_add]
      have hm_pos : 1 ≤ n / p ^ t := by
        have := div_le_div_right_nat (c := p ^ t) hle1
        rwa [Nat.div_self hd] at this
      have hm_lt : n / p ^ t < 1806 := by
        by_cases h : n / p ^ t < 1806
        · exact h
        · exfalso
          apply hle2
          have h1 : 1806 * p ^ t ≤ n := by
            have hmd := Nat.mul_div_le n (p ^ t)
            have hge : 1806 ≤ n / p ^ t := Nat.le_of_not_lt h
            have hmul : 1806 * p ^ t ≤ (n / p ^ t) * p ^ t := Nat.mul_le_mul_right (p ^ t) hge
            rw [Nat.mul_comm (n / p ^ t) (p ^ t)] at hmul
            exact Nat.le_trans hmul hmd
          have h2 : (1806 * p ^ t) / 1806 ≤ n / 1806 := div_le_div_right_nat h1
          rwa [Nat.mul_div_right _ (Nat.succ_pos 1805)] at h2
      have hlt := sylvester_div_sum_lt (n / p ^ t) hm_pos hm_lt
      rw [Nat.add_comm 1]
      exact hlt
  · have hle2 : ¬ (p ^ t ≤ k5) := fun h => hle1 (Nat.le_trans h (Nat.div_le_self n 1806))
    simp only [hle1, hle2, ↓reduceIte, Nat.zero_add]
    exact sylvester_div_sum_le (n / p ^ t)

/-! ### Small-Range Certificate (`1 ≤ n ≤ 2048`) for `lcm0 n < 3 ^ n` -/

def smallestDivAux (n d fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 =>
    if d * d > n then n
    else if n % d == 0 then d
    else smallestDivAux n (d + 1) fuel'

def smallestDiv (n : Nat) : Nat :=
  if n < 2 then n else smallestDivAux n 2 50

def stripDivAux (n p fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 =>
    if n % p == 0 then stripDivAux (n / p) p fuel'
    else n

/-- Structural fuel-based GCD for fast kernel reduction (zero well-founded unfolding). -/
def gcdFuel (a b : Nat) : Nat → Nat
  | 0 => b
  | fuel + 1 => if a == 0 then b else gcdFuel (b % a) a fuel

theorem gcdFuel_eq_one_imp_gcd_eq_one : ∀ fuel a b,
    gcdFuel a b fuel = 1 → Nat.gcd a b = 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b h
    unfold gcdFuel at h
    subst h
    exact Nat.gcd_one_right a
  | succ f ih =>
    intro a b h
    unfold gcdFuel at h
    by_cases ha : a = 0
    · subst ha
      simp at h
      subst h
      exact Nat.gcd_zero_left 1
    · simp only [beq_iff_eq, ha, ↓reduceIte] at h
      have hrec := ih (b % a) a h
      rw [Nat.gcd_rec]
      exact hrec

/-- Upper-bound step multiplier `stepFactor m` satisfying `lcm0 m ∣ lcm0 (m - 1) * stepFactor m`. -/
def stepFactor (m : Nat) : Nat :=
  if m < 2 then 1
  else
    let p := smallestDiv m
    let r := stripDivAux m p 12
    if r == 1 then p
    else if gcdFuel (m / r) r 20 == 1 && 1 < r && r < m then 1
    else m

theorem smallestDivAux_props : ∀ fuel n d, 2 ≤ d → d ≤ n →
    (smallestDivAux n d fuel ∣ n) ∧ 2 ≤ smallestDivAux n d fuel ∧ smallestDivAux n d fuel ≤ n := by
  intro fuel
  induction fuel with
  | zero => intro n d hd hdn; unfold smallestDivAux; exact ⟨Nat.dvd_refl n, by omega, Nat.le_refl n⟩
  | succ f ih =>
    intro n d hd hdn
    unfold smallestDivAux
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte]; exact ⟨Nat.dvd_refl n, by omega, Nat.le_refl n⟩
    · simp only [hgt, ↓reduceIte]
      by_cases hmod : n % d = 0
      · simp only [beq_iff_eq, hmod, ↓reduceIte]
        exact ⟨Nat.dvd_of_mod_eq_zero hmod, hd, hdn⟩
      · simp only [beq_iff_eq, hmod, ↓reduceIte]
        have hlt : d < n := by
          have : d * d ≤ n := by omega
          have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
          omega
        exact ih n (d + 1) (by omega) (by omega)

theorem stripDivAux_spec : ∀ fuel n p, 2 ≤ p → 0 < n →
    ∃ k, p ^ k * stripDivAux n p fuel = n ∧ 0 < stripDivAux n p fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro n p _ hn
    exact ⟨0, by simp [stripDivAux], hn⟩
  | succ f ih =>
    intro n p hp hn
    unfold stripDivAux
    by_cases hmod : n % p = 0
    · simp only [beq_iff_eq, hmod, ↓reduceIte]
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pos : 0 < n / p := by
        rcases hdvd with ⟨q, hq⟩
        rw [hq, Nat.mul_div_right q (by omega)]
        cases q with
        | zero => simp at hq; omega
        | succ _ => exact Nat.succ_pos _
      rcases ih (n / p) p hp hdiv_pos with ⟨k, hk, hrpos⟩
      refine ⟨k + 1, ?_, hrpos⟩
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
      calc p ^ (k + 1) * stripDivAux (n / p) p f
          = p * (p ^ k * stripDivAux (n / p) p f) := by rw [Nat.pow_succ]; ac_rfl
        _ = p * (n / p) := by rw [hk]
        _ = n := hmul
    · simp only [beq_iff_eq, hmod, ↓reduceIte]
      exact ⟨0, by simp, hn⟩

theorem mul_dvd_of_gcd_eq_one {a b c : Nat} (hcop : Nat.gcd a b = 1)
    (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  rcases ha with ⟨q, hq⟩
  have hbq : b ∣ q := by
    have : b ∣ a * q := by rw [← hq]; exact hb
    rw [Nat.gcd_comm] at hcop
    exact dvd_of_gcd_eq_one_mul hcop this
  rcases hbq with ⟨r, hr⟩
  exact ⟨r, by rw [hq, hr, Nat.mul_assoc]⟩

theorem lcm0_dvd_mul_stepFactor (m : Nat) (hm : 1 ≤ m) :
    lcm0 m ∣ lcm0 (m - 1) * stepFactor m := by
  cases m with
  | zero => omega
  | succ m' =>
    have hsub : m' + 1 - 1 = m' := Nat.add_sub_cancel m' 1
    rw [hsub]
    conv => lhs; unfold lcm0 lcmBlock
    rw [Nat.zero_add]
    apply Nat.lcm_dvd
    · exact Nat.dvd_mul_right (lcm0 m') _
    · by_cases hm1 : m' + 1 < 2
      · have hm0 : m' = 0 := by omega
        subst hm0; simp [stepFactor, lcm0, lcmBlock]
      · unfold stepFactor
        simp only [hm1, ↓reduceIte]
        have hsd := smallestDivAux_props 50 (m' + 1) 2 (by omega) (by omega)
        have hp_def : smallestDiv (m' + 1) = smallestDivAux (m' + 1) 2 50 := by
          unfold smallestDiv; simp [hm1]
        rw [← hp_def] at hsd
        generalize hp_eq : smallestDiv (m' + 1) = p at hsd ⊢
        generalize hr_eq : stripDivAux (m' + 1) p 12 = r
        rcases stripDivAux_spec 12 (m' + 1) p hsd.2.1 (Nat.succ_pos m') with ⟨k, hk, hrpos⟩
        rw [hr_eq] at hk hrpos
        by_cases hr1 : r = 1
        · simp only [beq_iff_eq, hr1, ↓reduceIte]
          rw [hr1, Nat.mul_one] at hk
          cases k with
          | zero => simp at hk; omega
          | succ k' =>
            cases k' with
            | zero =>
              simp at hk
              rw [← hk]
              exact Nat.dvd_mul_left p _
            | succ k'' =>
              have hlt : p ^ (k'' + 1) ≤ m' := by
                have h2 : p ^ (k'' + 1) * 2 ≤ p ^ (k'' + 1) * p :=
                  Nat.mul_le_mul_left _ hsd.2.1
                have hpos : 1 ≤ p ^ (k'' + 1) := Nat.pow_pos (by omega)
                rw [Nat.pow_succ] at hk
                omega
              have hd1 : p ^ (k'' + 1) ∣ lcm0 m' := by
                have := dvd_lcmBlock (m := 0) (k := m') (i := p ^ (k'' + 1)) (Nat.pow_pos (by omega)) hlt
                simpa using this
              rw [← hk, Nat.pow_succ]
              exact Nat.mul_dvd_mul_right hd1 p
        · simp only [beq_iff_eq, hr1, ↓reduceIte]
          by_cases hcond : (gcdFuel ((m' + 1) / r) r 20 == 1 && 1 < r && r < m' + 1) = true
          · simp only [hcond, ↓reduceIte, Nat.mul_one]
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            rcases hcond with ⟨⟨hcop_fuel, hr_gt1⟩, hr_lt⟩
            have hcop : Nat.gcd ((m' + 1) / r) r = 1 :=
              gcdFuel_eq_one_imp_gcd_eq_one 20 ((m' + 1) / r) r hcop_fuel
            have hrdvd : r ∣ m' + 1 := ⟨p ^ k, by rw [Nat.mul_comm, hk]⟩
            have hq_eq : (m' + 1) / r = p ^ k := by
              rw [← hk, Nat.mul_div_left (p ^ k) hrpos]
            have hq_pos : 1 ≤ (m' + 1) / r := by rw [hq_eq]; exact Nat.pow_pos (by omega)
            have hq_lt : (m' + 1) / r ≤ m' := by
              have hmul : (m' + 1) / r * 2 ≤ (m' + 1) / r * r :=
                Nat.mul_le_mul_left _ (by omega)
              have heq : (m' + 1) / r * r = m' + 1 := by rw [hq_eq]; exact hk
              omega
            have hdq : (m' + 1) / r ∣ lcm0 m' := by
              have := dvd_lcmBlock (m := 0) (k := m') (i := (m' + 1) / r) hq_pos hq_lt
              simpa using this
            have hdr : r ∣ lcm0 m' := by
              have := dvd_lcmBlock (m := 0) (k := m') (i := r) (by omega) (by omega)
              simpa using this
            have hprod := mul_dvd_of_gcd_eq_one hcop hdq hdr
            have heq : (m' + 1) / r * r = m' + 1 := by rw [hq_eq]; exact hk
            rwa [heq] at hprod
          · simp only [hcond, ↓reduceIte]
            exact Nat.dvd_mul_left (m' + 1) _

theorem lcm0_le_mul_stepFactor (m : Nat) (hm : 1 ≤ m) :
    lcm0 m ≤ lcm0 (m - 1) * stepFactor m := by
  have hdvd := lcm0_dvd_mul_stepFactor m hm
  have hsf_pos : 0 < stepFactor m := by
    unfold stepFactor
    by_cases h1 : m < 2
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      have hsd := smallestDivAux_props 50 m 2 (by omega) (by omega)
      have hp_def : smallestDiv m = smallestDivAux m 2 50 := by unfold smallestDiv; simp [h1]
      rw [← hp_def] at hsd
      split
      · exact Nat.lt_of_lt_of_le (by omega) hsd.2.1
      · split
        · exact Nat.succ_pos 0
        · omega
  exact Nat.le_of_dvd (Nat.mul_pos (lcmBlock_pos 0 (m - 1)) hsf_pos) hdvd

/-- Scale-5 integer-log ceiling: returns `some e` with `val ≤ 3 ^ e` (checked in one pass!). -/
def log3Ceil5Aux (val pw e fuel : Nat) : Option Nat :=
  match fuel with
  | 0 => if val ≤ pw then some e else none
  | fuel' + 1 =>
    if val ≤ pw then some e
    else log3Ceil5Aux val (pw * 3) (e + 1) fuel'

theorem log3Ceil5Aux_sound : ∀ fuel val pw e res,
    pw = 3 ^ e → log3Ceil5Aux val pw e fuel = some res → val ≤ 3 ^ res := by
  intro fuel
  induction fuel with
  | zero =>
    intro val pw e res hpw h
    unfold log3Ceil5Aux at h
    by_cases hle : val ≤ pw
    · simp only [hle, ↓reduceIte, Option.some.injEq] at h
      rw [← h, ← hpw]; exact hle
    · simp only [hle, ↓reduceIte] at h; contradiction
  | succ f ih =>
    intro val pw e res hpw h
    unfold log3Ceil5Aux at h
    by_cases hle : val ≤ pw
    · simp only [hle, ↓reduceIte, Option.some.injEq] at h
      rw [← h, ← hpw]; exact hle
    · simp only [hle, ↓reduceIte] at h
      exact ih val (pw * 3) (e + 1) res (by rw [hpw, Nat.pow_succ]) h

def verifyStep5 (m acc : Nat) : Option Nat :=
  let sf := stepFactor m
  if sf == 1 then
    if acc < 5 * m then some acc else none
  else
    match log3Ceil5Aux (sf ^ 5) 1 0 40 with
    | none => none
    | some u =>
      let acc' := acc + u
      if acc' < 5 * m then some acc' else none

def verifyTree5 (depth lo acc : Nat) : Option Nat :=
  match depth with
  | 0 => verifyStep5 lo acc
  | d + 1 =>
    match verifyTree5 d lo acc with
    | none => none
    | some acc1 => verifyTree5 d (lo + 2 ^ d) acc1

theorem pow_lt_pow_right_nat {b m n : Nat} (hb : 2 ≤ b) (hmn : m < n) : b ^ m < b ^ n := by
  have hgen : ∀ d, b ^ m < b ^ (m + d + 1) := by
    intro d
    induction d with
    | zero =>
      rw [Nat.add_zero, Nat.pow_succ]
      have hpos : 0 < b ^ m := Nat.pow_pos (by omega)
      have : b ^ m * 2 ≤ b ^ m * b := Nat.mul_le_mul_left _ hb
      omega
    | succ d ih =>
      have hassoc : m + (d + 1) + 1 = (m + d + 1) + 1 := by omega
      rw [hassoc, Nat.pow_succ]
      have hpos : 0 < b ^ (m + d + 1) := Nat.pow_pos (by omega)
      have : b ^ (m + d + 1) * 2 ≤ b ^ (m + d + 1) * b := Nat.mul_le_mul_left _ hb
      omega
  have heq : n = m + (n - m - 1) + 1 := by omega
  rw [heq]
  exact hgen (n - m - 1)

theorem pow_lt_pow_left_nat {a b k : Nat} (hab : a < b) (hk : 1 ≤ k) : a ^ k < b ^ k := by
  cases k with
  | zero => omega
  | succ k' =>
    clear hk
    induction k' with
    | zero => simpa using hab
    | succ k'' ih =>
      rw [Nat.pow_succ a, Nat.pow_succ b]
      have h1 : a ^ (k'' + 1) * a ≤ b ^ (k'' + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt ih)
      have h2 : b ^ (k'' + 1) * a < b ^ (k'' + 1) * b :=
        Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos (by omega))
      exact Nat.lt_of_le_of_lt h1 h2

theorem pow_mul_le_of_base {a b c r s : Nat} (h : a * b ^ r ≤ c ^ r) :
    a ^ s * b ^ (r * s) ≤ c ^ (r * s) := by
  have h1 : (a * b ^ r) ^ s ≤ (c ^ r) ^ s := Nat.pow_le_pow_left h s
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
  exact h1

/-- Pure `Init` integer square root `isqrt n = ⌊√n⌋` via linear search from `0` (proved spec). -/
def isqrtAux (n r : Nat) : Nat → Nat
  | 0 => r
  | fuel + 1 =>
    if (r + 1) * (r + 1) ≤ n then isqrtAux n (r + 1) fuel else r

def isqrt (n : Nat) : Nat := isqrtAux n 0 n

theorem isqrtAux_spec : ∀ fuel n r, r * r ≤ n → n < (r + fuel + 1) * (r + fuel + 1) →
    isqrtAux n r fuel * isqrtAux n r fuel ≤ n ∧
    n < (isqrtAux n r fuel + 1) * (isqrtAux n r fuel + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n r hr hlt
    unfold isqrtAux
    exact ⟨hr, by simpa using hlt⟩
  | succ f ih =>
    intro n r hr hlt
    unfold isqrtAux
    by_cases hstep : (r + 1) * (r + 1) ≤ n
    · simp only [hstep, ↓reduceIte]
      have hlt' : n < (r + 1 + f + 1) * (r + 1 + f + 1) := by
        have : r + 1 + f + 1 = r + (f + 1) + 1 := by omega
        rw [this]; exact hlt
      exact ih n (r + 1) hstep hlt'
    · simp only [hstep, ↓reduceIte]
      exact ⟨hr, by omega⟩

theorem isqrt_sq_le (n : Nat) : isqrt n * isqrt n ≤ n := by
  unfold isqrt
  have hlt : n < (0 + n + 1) * (0 + n + 1) := by
    rw [Nat.zero_add, Nat.add_mul, Nat.mul_add]; omega
  exact (isqrtAux_spec n n 0 (by simp) hlt).1

theorem lt_succ_isqrt_sq (n : Nat) : n < (isqrt n + 1) * (isqrt n + 1) := by
  unfold isqrt
  have hlt : n < (0 + n + 1) * (0 + n + 1) := by
    rw [Nat.zero_add, Nat.add_mul, Nat.mul_add]; omega
  exact (isqrtAux_spec n n 0 (by simp) hlt).2

theorem isqrt_le_self (n : Nat) : isqrt n ≤ n := by
  have hsq := isqrt_sq_le n
  cases h : isqrt n with
  | zero => omega
  | succ r =>
    rw [h] at hsq
    have : r + 1 ≤ (r + 1) * (r + 1) := by
      calc r + 1 = (r + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (r + 1) * (r + 1) := Nat.mul_le_mul_left (r + 1) (by omega)
    omega

theorem le_isqrt_of_sq_le {a n : Nat} (h : a * a ≤ n) : a ≤ isqrt n := by
  by_cases hle : a ≤ isqrt n
  · exact hle
  · exfalso
    have h1 : isqrt n + 1 ≤ a := by omega
    have h2 : (isqrt n + 1) * (isqrt n + 1) ≤ a * a := Nat.mul_le_mul h1 h1
    have h3 := lt_succ_isqrt_sq n
    omega

theorem isqrt_le_of_le_sq {a n : Nat} (h : n ≤ a * a) : isqrt n ≤ a := by
  by_cases hle : isqrt n ≤ a
  · exact hle
  · exfalso
    have h1 : a + 1 ≤ isqrt n := by omega
    have h2 : (a + 1) * (a + 1) ≤ isqrt n * isqrt n := Nat.mul_le_mul h1 h1
    have h3 := isqrt_sq_le n
    have h4 : a * a < (a + 1) * (a + 1) := by rw [Nat.add_mul, Nat.mul_add]; omega
    omega

theorem verifyTree5_sound : ∀ depth lo acc res,
    verifyTree5 depth lo acc = some res →
    1 ≤ lo →
    (lcm0 (lo - 1)) ^ 5 ≤ 3 ^ acc →
    (lcm0 (lo + 2 ^ depth - 1)) ^ 5 ≤ 3 ^ res ∧
    ∀ n, lo ≤ n → n < lo + 2 ^ depth → lcm0 n < 3 ^ n := by
  intro depth
  induction depth with
  | zero =>
    intro lo acc res h hlo hacc
    unfold verifyTree5 verifyStep5 at h
    have hstep : lcm0 lo ≤ lcm0 (lo - 1) * stepFactor lo := lcm0_le_mul_stepFactor lo hlo
    have hpow_and_lt : (lcm0 lo) ^ 5 ≤ 3 ^ res ∧ res < 5 * lo := by
      by_cases hsf1 : stepFactor lo = 1
      · simp only [beq_iff_eq, hsf1, ↓reduceIte] at h
        by_cases hlt : acc < 5 * lo
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [hsf1, Nat.mul_one] at hstep
          exact ⟨Nat.le_trans (Nat.pow_le_pow_left hstep 5) hacc, hlt⟩
        · simp only [hlt, ↓reduceIte] at h; contradiction
      · simp only [beq_iff_eq, hsf1, ↓reduceIte] at h
        cases hu : log3Ceil5Aux (stepFactor lo ^ 5) 1 0 40 with
        | none => rw [hu] at h; contradiction
        | some u =>
          rw [hu] at h
          have hsf : stepFactor lo ^ 5 ≤ 3 ^ u := log3Ceil5Aux_sound 40 _ 1 0 u rfl hu
          by_cases hlt : acc + u < 5 * lo
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
            refine ⟨?_, by omega⟩
            rw [← h, Nat.pow_add]
            calc (lcm0 lo) ^ 5
                ≤ (lcm0 (lo - 1) * stepFactor lo) ^ 5 := Nat.pow_le_pow_left hstep 5
              _ = (lcm0 (lo - 1)) ^ 5 * (stepFactor lo) ^ 5 := Nat.mul_pow _ _ 5
              _ ≤ 3 ^ acc * 3 ^ u := Nat.mul_le_mul hacc hsf
          · simp only [hlt, ↓reduceIte] at h; contradiction
    have heq_lo : lo + 2 ^ 0 - 1 = lo := by omega
    constructor
    · rw [heq_lo]; exact hpow_and_lt.1
    · intro n hn1 hn2
      have hneq : n = lo := by omega
      subst hneq
      have hlt5 : (lcm0 n) ^ 5 < (3 ^ n) ^ 5 := by
        rw [← Nat.pow_mul, Nat.mul_comm n 5]
        exact Nat.lt_of_le_of_lt hpow_and_lt.1 (pow_lt_pow_right_nat (by omega) hpow_and_lt.2)
      by_cases hge : lcm0 n < 3 ^ n
      · exact hge
      · exfalso
        have : (3 ^ n) ^ 5 ≤ (lcm0 n) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        omega
  | succ d ih =>
    intro lo acc res h hlo hacc
    unfold verifyTree5 at h
    cases h1 : verifyTree5 d lo acc with
    | none => rw [h1] at h; contradiction
    | some acc1 =>
      rw [h1] at h
      rcases ih lo acc acc1 h1 hlo hacc with ⟨hacc1, hleft⟩
      have hsub : lo + 2 ^ d - 1 = lo + 2 ^ d - 1 := rfl
      have hpow_pos : 0 < 2 ^ d := Nat.pow_pos (by decide)
      rcases ih (lo + 2 ^ d) acc1 res h (by omega) hacc1 with ⟨hres, hright⟩
      have hpow2 : lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d := by
        rw [Nat.pow_succ]; omega
      constructor
      · rw [hpow2]; exact hres
      · intro n hn1 hn2
        rw [hpow2] at hn2
        by_cases hmid : n < lo + 2 ^ d
        · exact hleft n hn1 hmid
        · exact hright n (by omega) hn2

theorem verifyTree5_2048_ok : (verifyTree5 11 1 0).isSome = true := by decide

theorem lcm0_lt_three_pow_small (n : Nat) (hn1 : 1 ≤ n) (hn2 : n < 2049) :
    lcm0 n < 3 ^ n := by
  have hok := verifyTree5_2048_ok
  cases hres : verifyTree5 11 1 0 with
  | none => rw [hres] at hok; contradiction
  | some res =>
    have hsound := verifyTree5_sound 11 1 0 res hres (Nat.le_refl 1) (by simp [lcm0, lcmBlock])
    exact hsound.2 n hn1 (by omega)

/-! ### Large-Range Induction (`n ≥ 2024`) & Hanson's Theorem `lcm0 n < 3 ^ n` -/

theorem sylvester_base_step1 :
    2 ^ 21 * 3 ^ 14 * 7 ^ 6 * 43 * 66 ^ 42 * 9 ≤ 3 ^ 42 * 65 ^ 42 * 8 := by decide

theorem sylvester_base_step2 :
    126 * 8 ^ 43 ≤ 9 ^ 43 := by decide

theorem sylvester_algebra_step {a b c d f g h : Nat}
    (h1 : a * b * c * d * f * 9 ≤ g * h * 8)
    (h2 : 126 * 8 ^ 43 ≤ 9 ^ 43) :
    (126 * d) * a ^ 43 * b ^ 43 * c ^ 43 * d ^ 42 * f ^ 43 ≤ g ^ 43 * h ^ 43 := by
  have hp : (a * b * c * d * f * 9) ^ 43 ≤ (g * h * 8) ^ 43 := Nat.pow_le_pow_left h1 43
  rw [Nat.mul_pow (a * b * c * d * f) 9 43, Nat.mul_pow (g * h) 8 43] at hp
  have hstep : 126 * (a * b * c * d * f) ^ 43 * 9 ^ 43 ≤ (g * h) ^ 43 * 9 ^ 43 := by
    calc 126 * (a * b * c * d * f) ^ 43 * 9 ^ 43
        = 126 * ((a * b * c * d * f) ^ 43 * 9 ^ 43) := Nat.mul_assoc _ _ _
      _ ≤ 126 * ((g * h) ^ 43 * 8 ^ 43) := Nat.mul_le_mul_left 126 hp
      _ = (g * h) ^ 43 * (126 * 8 ^ 43) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 126 ((g * h) ^ 43), Nat.mul_assoc]
      _ ≤ (g * h) ^ 43 * 9 ^ 43 := Nat.mul_le_mul_left _ h2
  have h3 : 126 * (a * b * c * d * f) ^ 43 ≤ (g * h) ^ 43 :=
    le_of_mul_le_mul_right_pos hstep (Nat.pow_pos (by omega))
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at h3
  have hd : d ^ 43 = d ^ 42 * d := Nat.pow_succ d 42
  rw [hd] at h3
  have hL : (126 * d) * a ^ 43 * b ^ 43 * c ^ 43 * d ^ 42 * f ^ 43 =
      126 * (a ^ 43 * b ^ 43 * c ^ 43 * (d ^ 42 * d) * f ^ 43) := by ac_rfl
  rw [hL]
  exact h3

theorem sylvester_contraction_const :
    3 * (2 ^ 21) ^ 43 * (3 ^ 14) ^ 43 * (7 ^ 6) ^ 43 * 43 ^ 42 * 1806 * (66 ^ 42) ^ 43 ≤
    (3 ^ 42) ^ 43 * (65 ^ 42) ^ 43 := by
  have h := sylvester_algebra_step (a := 2 ^ 21) (b := 3 ^ 14) (c := 7 ^ 6) (d := 43)
    (f := 66 ^ 42) (g := 3 ^ 42) (h := 65 ^ 42) sylvester_base_step1 sylvester_base_step2
  have hconst : 3 * 1806 = 126 * 43 := by decide
  have hcomm : ∀ x1 x2 x3 x4 x5 : Nat,
      3 * x1 * x2 * x3 * x4 * 1806 * x5 = (3 * 1806) * x1 * x2 * x3 * x4 * x5 := by
    intro x1 x2 x3 x4 x5; ac_rfl
  rw [hcomm, hconst]
  exact h

theorem pow66_gt_two_mul_pow65 : 2 * 65 ^ 46 < 66 ^ 46 := by decide

theorem poly4_step_le (m : Nat) (hm : 2024 ≤ m) : 65 * (m + 1) ^ 4 ≤ 66 * m ^ 4 := by
  have p2 : (m + 1) ^ 2 = m * m + 2 * m + 1 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have p3 : m ^ 3 = m * m * m := by
    rw [Nat.pow_succ, Nat.pow_two]
  have p4 : m ^ 4 = m * m * m * m := by
    rw [Nat.pow_succ, p3]
  have hexp : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by
    have h4 : (m + 1) ^ 4 = (m + 1) ^ 2 * (m + 1) ^ 2 := by rw [← Nat.pow_add]
    rw [h4, p2, p4, p3, Nat.pow_two]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_add]
    have t1 : m * m * (2 * m) = 2 * (m * m * m) := by ac_rfl
    have t2 : 2 * m * (m * m) = 2 * (m * m * m) := by ac_rfl
    have t3 : 2 * m * (2 * m) = 4 * (m * m) := by ac_rfl
    have t4 : m * m * (m * m) = m * m * m * m := by ac_rfl
    rw [t1, t2, t3, t4]; omega
  have h1 : 4 * m + 1 ≤ m ^ 2 := by
    rw [Nat.pow_two]
    have : 5 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
    omega
  have h2 : 7 * m ^ 2 ≤ m ^ 3 := by
    rw [Nat.pow_succ m 2, Nat.mul_comm (m ^ 2) m]
    exact Nat.mul_le_mul_right (m ^ 2) (by omega)
  have h3 : 65 * (5 * m ^ 3) ≤ m ^ 4 := by
    rw [Nat.pow_succ m 3, Nat.mul_comm (m ^ 3) m]
    have : 325 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right (m ^ 3) (by omega)
    omega
  rw [hexp]; omega

theorem poly4_lt_ratio_pow : ∀ n, 2024 ≤ n → n ^ 4 * 65 ^ n < 66 ^ n := by
  intro n hn
  have hgen : ∀ d m, m = 2024 + d → m ^ 4 * 65 ^ m < 66 ^ m := by
    intro d
    induction d with
    | zero =>
      intro m hm
      have hpoly_base : ∀ (x y z r s k : Nat), x < 2 ^ s → 2 * y ^ r ≤ z ^ r → r * s = k → 0 < y →
          x * y ^ k < z ^ k := by
        intro x y z r s k hx hyz hk hy
        have h1 : 2 ^ s * y ^ (r * s) ≤ z ^ (r * s) := pow_mul_le_of_base hyz
        rw [hk] at h1
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos hy)) h1
      exact hpoly_base (m ^ 4) 65 66 46 44 m (by subst hm; decide)
        (Nat.le_of_lt pow66_gt_two_mul_pow65) (by omega) (by omega)
    | succ d ih =>
      intro m hm
      have hm_eq : m = (m - 1) + 1 := by omega
      have hprev := ih (m - 1) (by omega)
      have hstep := poly4_step_le (m - 1) (by omega)
      rw [hm_eq, Nat.pow_succ 65, Nat.pow_succ 66]
      calc (m - 1 + 1) ^ 4 * (65 ^ (m - 1) * 65)
          = (65 * (m - 1 + 1) ^ 4) * 65 ^ (m - 1) := by
            rw [Nat.mul_comm (65 ^ (m - 1)) 65, ← Nat.mul_assoc, Nat.mul_comm ((m - 1 + 1) ^ 4) 65]
        _ ≤ (66 * (m - 1) ^ 4) * 65 ^ (m - 1) := Nat.mul_le_mul_right _ hstep
        _ = 66 * ((m - 1) ^ 4 * 65 ^ (m - 1)) := Nat.mul_assoc _ _ _
        _ < 66 * 66 ^ (m - 1) := Nat.mul_lt_mul_of_pos_left hprev (by omega)
        _ = 66 ^ (m - 1) * 66 := Nat.mul_comm _ _
  exact hgen (n - 2024) n (by omega)

/-- Helper: `((x ^ a) ^ b) ^ n = x ^ (a * b * n)` without evaluating closed powers. -/
theorem pow_pow_pow_le {x k a b c n : Nat} (hx : 0 < x) (h : k * (a * b) ≤ c * n)
    (heq : c = a * b) : (x ^ k) ^ (a * b) ≤ ((x ^ a) ^ b) ^ n := by
  rw [← Nat.pow_mul x k (a * b), ← Nat.pow_mul x a b, ← Nat.pow_mul x (a * b) n]
  subst heq
  exact Nat.pow_le_pow_right hx h

/-- **Hanson's Theorem (1972), 100% Unconditional in Pure Lean 4.14.0:**
    For ALL `n ≥ 1`, `lcm(1, 2, ..., n) < 3 ^ n`. -/
theorem lcm0_lt_three_pow : ∀ n, 1 ≤ n → lcm0 n < 3 ^ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hsmall : n < 2049
    · exact lcm0_lt_three_pow_small n hn hsmall
    · have hn_ge : 2024 ≤ n := by omega
      let k1 := n / 2
      let k2 := n / 3
      let k3 := n / 7
      let k4 := n / 43
      let k5 := n / 1806
      let S := k1 + k2 + k3 + k4 + k5
      have hk5_pos : 1 ≤ k5 := by
        have h1 : 1806 ≤ n := by omega
        have h2 : 1806 / 1806 ≤ n / 1806 := div_le_div_right_nat h1
        exact h2
      have hk5_lt : k5 < n := Nat.div_lt_self (by omega) (by decide)
      have hih : lcm0 k5 < 3 ^ k5 := ih k5 hk5_lt hk5_pos
      have hdvd := lcm0_dvd_sylvester_step n
      have hM_pos : 0 < prodBlock S (n - S) * multinom5 k1 k2 k3 k4 k5 :=
        Nat.mul_pos (prodBlock_pos S (n - S)) (multinom5_pos k1 k2 k3 k4 k5)
      have hle1 : lcm0 n ≤ lcm0 k5 * (prodBlock S (n - S) * multinom5 k1 k2 k3 k4 k5) :=
        Nat.le_of_dvd (Nat.mul_pos (lcmBlock_pos 0 k5) hM_pos) hdvd
      have hR : n - S ≤ 4 := sylvester_rem_le_four n
      have hSle : S ≤ n := sylvester_div_sum_le n
      have hpb : prodBlock S (n - S) ≤ n ^ 4 := by
        calc prodBlock S (n - S)
            ≤ (S + (n - S)) ^ (n - S) := prodBlock_le_pow S (n - S)
          _ = n ^ (n - S) := by rw [Nat.add_sub_cancel' hSle]
          _ ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) hR
      have hmult := multinom5_le_sylvester_pow k1 k2 k3 k4 k5
      have hle2 : lcm0 n ≤ n ^ 4 * (3 ^ k5 * 2 ^ k1 * 3 ^ k2 * 7 ^ k3 * 43 ^ k4 * 1806 ^ k5) := by
        calc lcm0 n
            ≤ lcm0 k5 * (prodBlock S (n - S) * multinom5 k1 k2 k3 k4 k5) := hle1
          _ ≤ 3 ^ k5 * (n ^ 4 * (2 ^ k1 * 3 ^ k2 * 7 ^ k3 * 43 ^ k4 * 1806 ^ k5)) :=
              Nat.mul_le_mul (Nat.le_of_lt hih) (Nat.mul_le_mul hpb hmult)
          _ = n ^ 4 * (3 ^ k5 * 2 ^ k1 * 3 ^ k2 * 7 ^ k3 * 43 ^ k4 * 1806 ^ k5) := by ac_rfl
      -- Raise to the `(42 * 43)`-th power via abstract exponent `E = 42 * 43`
      let E := 42 * 43
      let A := 3 * (2 ^ 21) ^ 43 * (3 ^ 14) ^ 43 * (7 ^ 6) ^ 43 * 43 ^ 42 * 1806
      have hpowE : (3 ^ k5 * 2 ^ k1 * 3 ^ k2 * 7 ^ k3 * 43 ^ k4 * 1806 ^ k5) ^ E ≤ A ^ n := by
        show (3 ^ k5 * 2 ^ k1 * 3 ^ k2 * 7 ^ k3 * 43 ^ k4 * 1806 ^ k5) ^ E ≤
          (3 * (2 ^ 21) ^ 43 * (3 ^ 14) ^ 43 * (7 ^ 6) ^ 43 * 43 ^ 42 * 1806) ^ n
        rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
        rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
        have f1 : (3 ^ k5) ^ E ≤ 3 ^ n := by
          rw [← Nat.pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm]; exact Nat.mul_div_le n 1806)
        have f2 : (2 ^ k1) ^ E ≤ ((2 ^ 21) ^ 43) ^ n := by
          rw [← Nat.pow_mul 2 k1 E, ← Nat.pow_mul 2 21 43, ← Nat.pow_mul 2 (21 * 43) n]
          have h := Nat.mul_div_le n 2
          have : k1 * E = (21 * 43) * (2 * k1) := by show k1 * (42 * 43) = _; ac_rfl
          rw [this]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (21 * 43) h)
        have f3 : (3 ^ k2) ^ E ≤ ((3 ^ 14) ^ 43) ^ n := by
          rw [← Nat.pow_mul 3 k2 E, ← Nat.pow_mul 3 14 43, ← Nat.pow_mul 3 (14 * 43) n]
          have h := Nat.mul_div_le n 3
          have : k2 * E = (14 * 43) * (3 * k2) := by show k2 * (42 * 43) = _; ac_rfl
          rw [this]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (14 * 43) h)
        have f4 : (7 ^ k3) ^ E ≤ ((7 ^ 6) ^ 43) ^ n := by
          rw [← Nat.pow_mul 7 k3 E, ← Nat.pow_mul 7 6 43, ← Nat.pow_mul 7 (6 * 43) n]
          have h := Nat.mul_div_le n 7
          have : k3 * E = (6 * 43) * (7 * k3) := by show k3 * (42 * 43) = _; ac_rfl
          rw [this]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (6 * 43) h)
        have f5 : (43 ^ k4) ^ E ≤ (43 ^ 42) ^ n := by
          rw [← Nat.pow_mul 43 k4 E, ← Nat.pow_mul 43 42 n]
          have h := Nat.mul_div_le n 43
          have : k4 * E = 42 * (43 * k4) := by show k4 * (42 * 43) = _; ac_rfl
          rw [this]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 42 h)
        have f6 : (1806 ^ k5) ^ E ≤ 1806 ^ n := by
          rw [← Nat.pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm]; exact Nat.mul_div_le n 1806)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1 f2) f3) f4) f5) f6
      have hlt_pow : (lcm0 n) ^ E < (3 ^ n) ^ E := by
        have hstep1 : (lcm0 n) ^ E * ((66 ^ 42) ^ 43) ^ n < (3 ^ n) ^ E * ((66 ^ 42) ^ 43) ^ n := by
          have hA : A ^ n * ((66 ^ 42) ^ 43) ^ n ≤ ((3 ^ 42) ^ 43) ^ n * ((65 ^ 42) ^ 43) ^ n := by
            have := Nat.pow_le_pow_left sylvester_contraction_const n
            rw [Nat.mul_pow A ((66 ^ 42) ^ 43) n, Nat.mul_pow ((3 ^ 42) ^ 43) ((65 ^ 42) ^ 43) n] at this
            exact this
          have hpoly : (n ^ 4) ^ E * ((65 ^ 42) ^ 43) ^ n < ((66 ^ 42) ^ 43) ^ n := by
            have hp := poly4_lt_ratio_pow n hn_ge
            have hpE : (n ^ 4 * 65 ^ n) ^ E < (66 ^ n) ^ E :=
              pow_lt_pow_left_nat hp (by decide)
            rw [Nat.mul_pow] at hpE
            have e65 : (65 ^ n) ^ E = ((65 ^ 42) ^ 43) ^ n := by
              rw [← Nat.pow_mul 65 n E, ← Nat.pow_mul 65 42 43, ← Nat.pow_mul 65 (42 * 43) n, Nat.mul_comm n E]
            have e66 : (66 ^ n) ^ E = ((66 ^ 42) ^ 43) ^ n := by
              rw [← Nat.pow_mul 66 n E, ← Nat.pow_mul 66 42 43, ← Nat.pow_mul 66 (42 * 43) n, Nat.mul_comm n E]
            rw [e65, e66] at hpE
            exact hpE
          have e3 : ((3 ^ 42) ^ 43) ^ n = (3 ^ n) ^ E := by
            rw [← Nat.pow_mul 3 42 43, ← Nat.pow_mul 3 (42 * 43) n, ← Nat.pow_mul 3 n E, Nat.mul_comm n E]
          have hbase : (lcm0 n) ^ E ≤ (n ^ 4) ^ E * A ^ n := by
            calc (lcm0 n) ^ E
                ≤ (n ^ 4 * (3 ^ k5 * 2 ^ k1 * 3 ^ k2 * 7 ^ k3 * 43 ^ k4 * 1806 ^ k5)) ^ E :=
                  Nat.pow_le_pow_left hle2 E
              _ = (n ^ 4) ^ E * (3 ^ k5 * 2 ^ k1 * 3 ^ k2 * 7 ^ k3 * 43 ^ k4 * 1806 ^ k5) ^ E :=
                  Nat.mul_pow _ _ E
              _ ≤ (n ^ 4) ^ E * A ^ n := Nat.mul_le_mul_left _ hpowE
          calc (lcm0 n) ^ E * ((66 ^ 42) ^ 43) ^ n
              ≤ ((n ^ 4) ^ E * A ^ n) * ((66 ^ 42) ^ 43) ^ n := Nat.mul_le_mul_right _ hbase
            _ = (n ^ 4) ^ E * (A ^ n * ((66 ^ 42) ^ 43) ^ n) := by ac_rfl
            _ ≤ (n ^ 4) ^ E * (((3 ^ 42) ^ 43) ^ n * ((65 ^ 42) ^ 43) ^ n) :=
                Nat.mul_le_mul_left _ hA
            _ = ((3 ^ 42) ^ 43) ^ n * ((n ^ 4) ^ E * ((65 ^ 42) ^ 43) ^ n) := by ac_rfl
            _ < ((3 ^ 42) ^ 43) ^ n * ((66 ^ 42) ^ 43) ^ n :=
                Nat.mul_lt_mul_of_pos_left hpoly (Nat.pow_pos (Nat.pow_pos (Nat.pow_pos (by omega))))
            _ = (3 ^ n) ^ E * ((66 ^ 42) ^ 43) ^ n := by rw [e3]
        by_cases hlt : (lcm0 n) ^ E < (3 ^ n) ^ E
        · exact hlt
        · exfalso
          have : (3 ^ n) ^ E * ((66 ^ 42) ^ 43) ^ n ≤ (lcm0 n) ^ E * ((66 ^ 42) ^ 43) ^ n :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      by_cases h : lcm0 n < 3 ^ n
      · exact h
      · exfalso
        have : (3 ^ n) ^ E ≤ (lcm0 n) ^ E := Nat.pow_le_pow_left (by omega) E
        omega

/-- **Lemma 4c (Exact Ratio Bound `m + k < 3 * (n + k)`):**
    If `k ≥ 1`, `n ≤ m`, and `lcmBlock m k = lcmBlock n k`, then `m + k < 3 * (n + k)`. -/
theorem erdos677_ratio_bound_three {k m n : Nat} (hk : 1 ≤ k) (hnm : n ≤ m)
    (heq : lcmBlock m k = lcmBlock n k) :
    m + k < 3 * (n + k) := by
  have h1 := pow_ratio_le_lcm0 hnm heq
  have h2 := lcm0_lt_three_pow k hk
  have hlt : (m + k) ^ k < (3 * (n + k)) ^ k := by
    rw [Nat.mul_pow]
    exact Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by omega)))
  by_cases h : m + k < 3 * (n + k)
  · exact h
  · exfalso
    have : (3 * (n + k)) ^ k ≤ (m + k) ^ k := Nat.pow_le_pow_left (by omega) k
    omega

/-- **Unconditional Far-Separation Exclusion (`m ≥ 3 * n + 2 * k`):**
    For all `k ≥ 1` and `m ≥ 3 * n + 2 * k`, `lcmBlock m k ≠ lcmBlock n k`. -/
theorem erdos677_of_m_ge_three_n_plus_two_k {k m n : Nat} (hk : 1 ≤ k)
    (hfar : 3 * n + 2 * k ≤ m) :
    lcmBlock m k ≠ lcmBlock n k := by
  intro heq
  have hlt := erdos677_ratio_bound_three hk (by omega) heq
  omega

/-! ## Section 5: Unconditional Prime in `(3t, 4t]`, Bertrand's Postulate & Lower-`m` Exclusions -/

/-- Sum `f 0 + f 1 + ... + f N`. -/
def sum0 (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | N + 1 => sum0 f N + f (N + 1)

theorem sum0_le_mul {f : Nat → Nat} {M N : Nat}
    (h : ∀ j, j ≤ N → f j ≤ M) :
    sum0 f N ≤ (N + 1) * M := by
  induction N with
  | zero =>
    unfold sum0; rw [Nat.one_mul]; exact h 0 (Nat.le_refl 0)
  | succ N ih =>
    unfold sum0
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h (N + 1) (Nat.le_refl _)
    rw [Nat.succ_mul]
    exact Nat.add_le_add h1 h2

/-- Binomial expansion `(x + y) ^ n = ∑_{j=0}^n choose n j * x^j * y^(n-j)`. -/
theorem add_pow_eq_sum0 : ∀ n x y,
    (x + y) ^ n = sum0 (fun j => choose n j * x ^ j * y ^ (n - j)) n := by
  intro n
  induction n with
  | zero => intro x y; simp [sum0, choose]
  | succ n ih =>
    intro x y
    rw [Nat.pow_succ, Nat.mul_comm _ (x + y), Nat.add_mul, ih x y]
    -- Split `x * sum0 + y * sum0` into `sum0` of `n + 1` terms
    have hmul_sum : ∀ c f N, c * sum0 f N = sum0 (fun j => c * f j) N := by
      intro c f N
      induction N with
      | zero => rfl
      | succ N ihN => unfold sum0; rw [Nat.mul_add, ihN]
    rw [hmul_sum, hmul_sum]
    -- Helper: `sum0 f (n + 1) = f 0 + sum0 (fun j => f (j + 1)) n`
    have hshift : ∀ f M, sum0 f (M + 1) = f 0 + sum0 (fun j => f (j + 1)) M := by
      intro f M
      induction M with
      | zero => rfl
      | succ M ihM =>
        conv => lhs; unfold sum0
        rw [ihM]
        conv => rhs; unfold sum0
        omega
    -- Also `sum0 f (n + 1) = sum0 f n + f (n + 1)`
    have hcombine : ∀ f g M, sum0 f M + sum0 g M = sum0 (fun j => f j + g j) M := by
      intro f g M
      induction M with
      | zero => rfl
      | succ M ihM => unfold sum0; rw [← ihM]; omega
    -- Rewrite RHS by separating `j = 0` and `j = n + 1`
    cases n with
    | zero =>
      simp [sum0, choose]; ac_rfl
    | succ n' =>
      -- Goal: `sum0 (x * ...) (n' + 1) + sum0 (y * ...) (n' + 1) = sum0 (choose (n'+2) j * ...) (n' + 2)`
      rw [hshift (fun j => choose (n' + 1 + 1) j * x ^ j * y ^ (n' + 1 + 1 - j)) (n' + 1)]
      have hsplit : sum0 (fun j => choose (n' + 1 + 1) (j + 1) * x ^ (j + 1) * y ^ (n' + 1 + 1 - (j + 1))) (n' + 1) =
          sum0 (fun j => choose (n' + 1 + 1) (j + 1) * x ^ (j + 1) * y ^ (n' + 1 + 1 - (j + 1))) n' +
          choose (n' + 1 + 1) (n' + 2) * x ^ (n' + 2) * y ^ 0 := by
        conv => lhs; unfold sum0
        have : n' + 1 + 1 - (n' + 1 + 1) = 0 := Nat.sub_self _
        rw [this]
      rw [hsplit]
      have h0 : choose (n' + 1 + 1) 0 * x ^ 0 * y ^ (n' + 1 + 1 - 0) =
          y * (choose (n' + 1) 0 * x ^ 0 * y ^ (n' + 1 - 0)) := by
        simp [choose, Nat.pow_succ]; ac_rfl
      have htop : choose (n' + 1 + 1) (n' + 2) * x ^ (n' + 2) * y ^ 0 =
          x * (choose (n' + 1) (n' + 1) * x ^ (n' + 1) * y ^ (n' + 1 - (n' + 1))) := by
        rw [choose_self, choose_self, Nat.sub_self]
        simp [Nat.pow_succ]; ac_rfl
      have hmid : sum0 (fun j => choose (n' + 1 + 1) (j + 1) * x ^ (j + 1) * y ^ (n' + 1 + 1 - (j + 1))) n' =
          sum0 (fun j => x * (choose (n' + 1) j * x ^ j * y ^ (n' + 1 - j))) n' +
          sum0 (fun j => y * (choose (n' + 1) (j + 1) * x ^ (j + 1) * y ^ (n' + 1 - (j + 1)))) n' := by
        rw [hcombine]
        have hpt : ∀ M, M ≤ n' →
            sum0 (fun j => choose (n' + 1 + 1) (j + 1) * x ^ (j + 1) * y ^ (n' + 1 + 1 - (j + 1))) M =
            sum0 (fun j => x * (choose (n' + 1) j * x ^ j * y ^ (n' + 1 - j)) +
                           y * (choose (n' + 1) (j + 1) * x ^ (j + 1) * y ^ (n' + 1 - (j + 1)))) M := by
          intro M
          induction M with
          | zero =>
            intro _
            unfold sum0 choose
            have e1 : n' + 1 + 1 - 1 = n' + 1 := by omega
            have e2 : n' + 1 - 1 = n' := by omega
            rw [e1, e2, Nat.add_mul, Nat.add_mul, Nat.pow_one, Nat.pow_zero, Nat.mul_one, Nat.sub_zero]
            have t2 : choose (n' + 1) 1 * x * y ^ (n' + 1) = y * (choose (n' + 1) 1 * x * y ^ n') := by
              rw [Nat.pow_succ y n']; ac_rfl
            rw [t2]; ac_rfl
          | succ M ihM =>
            intro hM
            unfold sum0
            rw [ihM (by omega)]
            congr 1
            conv => lhs; unfold choose
            have e1 : n' + 1 + 1 - (M + 1 + 1) = n' + 1 - (M + 1) := by omega
            have e2 : n' + 1 - (M + 1) = (n' + 1 - (M + 2)) + 1 := by omega
            rw [e1, Nat.add_mul, Nat.add_mul]
            have t1 : choose (n' + 1) (M + 1) * x ^ (M + 1 + 1) * y ^ (n' + 1 - (M + 1)) =
                x * (choose (n' + 1) (M + 1) * x ^ (M + 1) * y ^ (n' + 1 - (M + 1))) := by
              rw [Nat.pow_succ x (M + 1)]; ac_rfl
            have t2 : choose (n' + 1) (M + 1 + 1) * x ^ (M + 1 + 1) * y ^ (n' + 1 - (M + 1)) =
                y * (choose (n' + 1) (M + 1 + 1) * x ^ (M + 1 + 1) * y ^ (n' + 1 - (M + 1 + 1))) := by
              rw [e2, Nat.pow_succ y]; ac_rfl
            rw [t1, t2]
        exact hpt n' (Nat.le_refl n')
      rw [h0, htop, hmid]
      -- Expand LHS sums using `hshift` and `sum0 _ (n' + 1) = sum0 _ n' + _`
      conv => lhs; arg 1; unfold sum0
      rw [hshift (fun j => y * (choose (n' + 1) j * x ^ j * y ^ (n' + 1 - j))) n']
      omega

/-- Adjacent binomial ratio identity: `(j + 1) * choose n (j + 1) = (n - j) * choose n j`. -/
theorem succ_mul_choose_succ {n j : Nat} (hj : j < n) :
    (j + 1) * choose n (j + 1) = (n - j) * choose n j := by
  have h1 := choose_mul_fact_mul_fact n j (by omega)
  have h2 := choose_mul_fact_mul_fact n (j + 1) (by omega)
  have hf1 : fact (j + 1) = (j + 1) * fact j := rfl
  have hf2 : fact (n - j) = (n - j) * fact (n - (j + 1)) := by
    have hs : n - j = (n - (j + 1)) + 1 := by omega
    conv => lhs; rw [hs]
    change (n - (j + 1) + 1) * fact (n - (j + 1)) = (n - j) * fact (n - (j + 1))
    rw [← hs]
  have hprod : ((j + 1) * choose n (j + 1)) * (fact j * fact (n - (j + 1))) =
      ((n - j) * choose n j) * (fact j * fact (n - (j + 1))) := by
    calc ((j + 1) * choose n (j + 1)) * (fact j * fact (n - (j + 1)))
        = choose n (j + 1) * ((j + 1) * fact j) * fact (n - (j + 1)) := by ac_rfl
      _ = choose n (j + 1) * fact (j + 1) * fact (n - (j + 1)) := by rw [← hf1]
      _ = fact n := h2
      _ = choose n j * fact j * fact (n - j) := h1.symm
      _ = choose n j * fact j * ((n - j) * fact (n - (j + 1))) := by rw [hf2]
      _ = ((n - j) * choose n j) * (fact j * fact (n - (j + 1))) := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos j) (fact_pos (n - (j + 1)))) hprod

/-- Lower bound on `choose (4 * t) t`: `256 ^ t ≤ (4 * t + 1) * (choose (4 * t) t * 27 ^ t)`. -/
theorem pow256_le_choose_4t (t : Nat) :
    256 ^ t ≤ (4 * t + 1) * (choose (4 * t) t * 27 ^ t) := by
  have h256 : 256 ^ t = (1 + 3) ^ (4 * t) := by
    have : 256 = (1 + 3) ^ 4 := by decide
    rw [this, ← Nat.pow_mul]
  have h27 : 27 ^ t = 3 ^ (4 * t - t) := by
    have : 27 = 3 ^ 3 := by decide
    have hs : 4 * t - t = 3 * t := by omega
    rw [this, hs, ← Nat.pow_mul]
  rw [h256, h27, add_pow_eq_sum0 (4 * t) 1 3]
  apply sum0_le_mul
  intro j hj
  rw [Nat.one_pow, Nat.mul_one]
  -- Unimodality of `f j = choose (4*t) j * 3^(4*t - j)` peaking at `j = t`
  have hup : ∀ a, a < t →
      choose (4 * t) a * 3 ^ (4 * t - a) ≤ choose (4 * t) (a + 1) * 3 ^ (4 * t - (a + 1)) := by
    intro a ha
    have hs : 4 * t - a = (4 * t - (a + 1)) + 1 := by omega
    rw [hs, Nat.pow_succ]
    have hratio := succ_mul_choose_succ (n := 4 * t) (j := a) (by omega)
    have hmul : (a + 1) * (choose (4 * t) a * (3 ^ (4 * t - (a + 1)) * 3)) ≤
        (a + 1) * (choose (4 * t) (a + 1) * 3 ^ (4 * t - (a + 1))) := by
      calc (a + 1) * (choose (4 * t) a * (3 ^ (4 * t - (a + 1)) * 3))
          = (3 * (a + 1)) * choose (4 * t) a * 3 ^ (4 * t - (a + 1)) := by ac_rfl
        _ ≤ (4 * t - a) * choose (4 * t) a * 3 ^ (4 * t - (a + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = (a + 1) * choose (4 * t) (a + 1) * 3 ^ (4 * t - (a + 1)) := by rw [hratio]
        _ = (a + 1) * (choose (4 * t) (a + 1) * 3 ^ (4 * t - (a + 1))) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos a)
  have hdown : ∀ a, t ≤ a → a < 4 * t →
      choose (4 * t) (a + 1) * 3 ^ (4 * t - (a + 1)) ≤ choose (4 * t) a * 3 ^ (4 * t - a) := by
    intro a ha1 ha2
    have hs : 4 * t - a = (4 * t - (a + 1)) + 1 := by omega
    rw [hs, Nat.pow_succ]
    have hratio := succ_mul_choose_succ (n := 4 * t) (j := a) (by omega)
    have hmul : (a + 1) * (choose (4 * t) (a + 1) * 3 ^ (4 * t - (a + 1))) ≤
        (a + 1) * (choose (4 * t) a * (3 ^ (4 * t - (a + 1)) * 3)) := by
      calc (a + 1) * (choose (4 * t) (a + 1) * 3 ^ (4 * t - (a + 1)))
          = ((a + 1) * choose (4 * t) (a + 1)) * 3 ^ (4 * t - (a + 1)) := by ac_rfl
        _ = (4 * t - a) * choose (4 * t) a * 3 ^ (4 * t - (a + 1)) := by rw [hratio]
        _ ≤ (3 * (a + 1)) * choose (4 * t) a * 3 ^ (4 * t - (a + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = (a + 1) * (choose (4 * t) a * (3 ^ (4 * t - (a + 1)) * 3)) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos a)
  by_cases hjt : j ≤ t
  · have hwalk : ∀ d, j + d ≤ t →
        choose (4 * t) j * 3 ^ (4 * t - j) ≤ choose (4 * t) (j + d) * 3 ^ (4 * t - (j + d)) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ihd =>
        intro hd
        exact Nat.le_trans (ihd (by omega)) (hup (j + d) (by omega))
    have := hwalk (t - j) (by omega)
    have heq : j + (t - j) = t := by omega
    rwa [heq] at this
  · have hwalk : ∀ d, t + d ≤ 4 * t →
        choose (4 * t) (t + d) * 3 ^ (4 * t - (t + d)) ≤ choose (4 * t) t * 3 ^ (4 * t - t) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ihd =>
        intro hd
        exact Nat.le_trans (hdown (t + d) (by omega) (by omega)) (ihd (by omega))
    have := hwalk (j - t) (by omega)
    have heq : t + (j - t) = j := by omega
    rwa [heq] at this

/-- If no prime lies in `(3*t, 4*t]`, then `choose (4*t) t ∣ lcm0 (isqrt (4*t)) * lcm0 (2*t)`. -/
theorem choose_4t_dvd_of_no_prime {t : Nat} (ht : 2 ≤ t)
    (hno : ∀ p, IsPrime p → 3 * t < p → 4 * t < p) :
    choose (4 * t) t ∣ lcm0 (isqrt (4 * t)) * lcm0 (2 * t) := by
  apply dvd_of_forall_padicVal_le _ _ (choose_pos (by omega))
    (Nat.mul_pos (lcmBlock_pos 0 _) (lcmBlock_pos 0 _))
  intro p hp
  have hfact := choose_mul_fact_mul_fact (4 * t) t (by omega)
  have hsub : 4 * t - t = 3 * t := by omega
  rw [hsub] at hfact
  have hval_eq : padicVal p (choose (4 * t) t) + padicVal p (fact t) + padicVal p (fact (3 * t)) =
      padicVal p (fact (4 * t)) := by
    have h := congrArg (padicVal p) hfact
    rw [padicVal_mul hp (Nat.mul_pos (choose_pos (by omega)) (fact_pos t)) (fact_pos (3 * t))] at h
    rw [padicVal_mul hp (choose_pos (by omega)) (fact_pos t)] at h
    exact h
  rw [padicVal_mul hp (lcmBlock_pos 0 _) (lcmBlock_pos 0 _)]
  suffices hsum : padicVal p (fact (4 * t)) ≤
      padicVal p (lcm0 (isqrt (4 * t))) + padicVal p (lcm0 (2 * t)) +
      padicVal p (fact t) + padicVal p (fact (3 * t)) by
    unfold lcm0 at hsum
    omega
  have hsqrt_le : isqrt (4 * t) ≤ 4 * t := isqrt_le_self (4 * t)
  rw [padicVal_fact_eq_sum1 hp (Nat.le_refl (4 * t))]
  rw [padicVal_lcm0_eq_sum1 hp hsqrt_le]
  rw [padicVal_lcm0_eq_sum1 hp (by omega : 2 * t ≤ 4 * t)]
  rw [padicVal_fact_eq_sum1 hp (by omega : t ≤ 4 * t)]
  rw [padicVal_fact_eq_sum1 hp (by omega : 3 * t ≤ 4 * t)]
  -- Compare term-by-term for each `s ∈ [1, 4*t]`:
  -- Every `s` with `p^s ≤ 4*t` has `(4*t)/p^s - t/p^s - (3*t)/p^s ≤ 1`.
  -- For `p > 2*t`: if `p > 3*t` then by `hno`, `p > 4*t`, so `p^s > 4*t` for all `s ≥ 1`;
  --   if `2*t < p ≤ 3*t`, for `s = 1`, `(4*t)/p = 1`, `(3*t)/p = 1`, `t/p = 0`; for `s ≥ 2`, `p^s ≥ p^2 > 4*t`.
  -- For `p ≤ 2*t`:
  --   if `p > isqrt (4*t)`, then `p^2 > 4*t`, so only `s = 1` can have `p^s ≤ 4*t`, and `p^1 ≤ 2*t`!
  --   if `p ≤ isqrt (4*t)`, then `padicVal p (lcm0 (4*t)) ≤ padicVal p (lcm0 (2*t)) + 1 ≤ padicVal p (lcm0 (2*t)) + padicVal p (lcm0 (isqrt (4*t)))`!
  have hterm_le : ∀ s, 1 ≤ s →
      (4 * t) / p ^ s ≤ (if p ^ s ≤ 4 * t then 1 else 0) + t / p ^ s + (3 * t) / p ^ s := by
    intro s _
    have hd : 0 < p ^ s := Nat.pow_pos hp.pos
    by_cases hle : p ^ s ≤ 4 * t
    · simp only [hle, ↓reduceIte]
      have h1 := Nat.div_add_mod t (p ^ s)
      have h2 := Nat.div_add_mod (3 * t) (p ^ s)
      have h3 := Nat.mul_div_le (4 * t) (p ^ s)
      have r1 : t % p ^ s < p ^ s := Nat.mod_lt t hd
      have r2 : (3 * t) % p ^ s < p ^ s := Nat.mod_lt (3 * t) hd
      have hmul : p ^ s * ((4 * t) / p ^ s) < p ^ s * (t / p ^ s + (3 * t) / p ^ s + 2) := by
        calc p ^ s * ((4 * t) / p ^ s) ≤ 4 * t := h3
          _ = t + 3 * t := by omega
          _ = (p ^ s * (t / p ^ s) + t % p ^ s) + (p ^ s * ((3 * t) / p ^ s) + (3 * t) % p ^ s) := by rw [h1, h2]
          _ < (p ^ s * (t / p ^ s) + p ^ s) + (p ^ s * ((3 * t) / p ^ s) + p ^ s) := by omega
          _ = p ^ s * (t / p ^ s + (3 * t) / p ^ s + 2) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_two]; omega
      have hlt := Nat.lt_of_mul_lt_mul_left hmul
      omega
    · simp only [hle, ↓reduceIte, Nat.zero_add]
      have h0 : (4 * t) / p ^ s = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0]; exact Nat.zero_le _
  by_cases hp_gt2 : 2 * t < p
  · -- Case `p > 2 * t`: show `padicVal p (fact (4*t)) ≤ padicVal p (fact t) + padicVal p (fact (3*t))`!
    have hzero : sum1 (fun s => (4 * t) / p ^ s) (4 * t) ≤
        sum1 (fun s => t / p ^ s) (4 * t) + sum1 (fun s => (3 * t) / p ^ s) (4 * t) := by
      rw [← sum1_add]
      apply sum1_le_sum1
      intro s hs1 _
      cases s with
      | zero => omega
      | succ s' =>
        cases s' with
        | zero =>
          rw [Nat.pow_one]
          by_cases hp_gt3 : 3 * t < p
          · have hp_gt4 : 4 * t < p := hno p hp hp_gt3
            rw [Nat.div_eq_of_lt hp_gt4]; exact Nat.zero_le _
          · have h1 : (4 * t) / p ≤ 1 := by
              have hlt : 4 * t < 2 * p := by omega
              have hmd := Nat.mul_div_le (4 * t) p
              have : p * ((4 * t) / p) < p * 2 := by omega
              have := Nat.lt_of_mul_lt_mul_left this
              omega
            have h2 : 1 ≤ (3 * t) / p := by
              have hle : p ≤ 3 * t := by omega
              have := div_le_div_right_nat (c := p) hle
              rwa [Nat.div_self hp.pos] at this
            exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_add_left _ _))
        | succ s'' =>
          have hpow_gt : 4 * t < p ^ (s'' + 2) := by
            have hp2 : p ^ 2 ≤ p ^ (s'' + 2) := Nat.pow_le_pow_right hp.pos (by omega)
            have hsq : 4 * t < p * p := by
              have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp.1
              have : 2 * (2 * t) < 2 * p := by omega
              omega
            rw [Nat.pow_two] at hp2; omega
          rw [Nat.div_eq_of_lt hpow_gt]; exact Nat.zero_le _
    omega
  · -- Case `p ≤ 2 * t`:
    have hp_le2 : p ≤ 2 * t := by omega
    by_cases hp_sq : p ≤ isqrt (4 * t)
    · -- `padicVal p (lcm0 (4*t)) ≤ padicVal p (lcm0 (2*t)) + 1` and `1 ≤ padicVal p (lcm0 (isqrt (4*t)))`
      have h1 : sum1 (fun s => (4 * t) / p ^ s) (4 * t) ≤
          sum1 (fun s => if p ^ s ≤ 4 * t then 1 else 0) (4 * t) +
          sum1 (fun s => t / p ^ s) (4 * t) + sum1 (fun s => (3 * t) / p ^ s) (4 * t) := by
        rw [← sum1_add, ← sum1_add]
        exact sum1_le_sum1 (fun s hs1 _ => hterm_le s hs1)
      have h2 : sum1 (fun s => if p ^ s ≤ 4 * t then 1 else 0) (4 * t) ≤
          sum1 (fun s => if p ^ s ≤ 2 * t then 1 else 0) (4 * t) + 1 := by
        rw [← padicVal_lcm0_eq_sum1 hp (Nat.le_refl (4 * t))]
        rw [← padicVal_lcm0_eq_sum1 hp (by omega : 2 * t ≤ 4 * t)]
        cases hv : padicVal p (lcm0 (4 * t)) with
        | zero => omega
        | succ v =>
          have hd : p ^ (v + 1) ∣ lcm0 (4 * t) := by
            rw [pow_dvd_iff_le_padicVal hp.1 (lcmBlock_pos 0 (4 * t)), hv]
            exact Nat.le_refl _
          rcases (prime_pow_dvd_lcmBlock_iff hp (by omega)).mp hd with ⟨i, hi1, hik, hdi⟩
          have hle4 : p ^ (v + 1) ≤ 4 * t := by
            have := Nat.le_of_dvd (by omega) hdi; omega
          have hle2 : p ^ v ≤ 2 * t := by
            rw [Nat.pow_succ] at hle4
            have : p ^ v * 2 ≤ p ^ v * p := Nat.mul_le_mul_left _ hp.1
            omega
          have hv_le : v ≤ padicVal p (lcm0 (2 * t)) := by
            rw [← pow_dvd_iff_le_padicVal hp.1 (lcmBlock_pos 0 (2 * t))]
            cases v with
            | zero => simp
            | succ v' =>
              rw [prime_pow_dvd_lcmBlock_iff hp (by omega)]
              exact ⟨p ^ (v' + 1), Nat.pow_pos hp.pos, hle2, by simp [Nat.dvd_refl]⟩
          omega
      have h3 : 1 ≤ sum1 (fun s => if p ^ s ≤ isqrt (4 * t) then 1 else 0) (4 * t) := by
        rw [← padicVal_lcm0_eq_sum1 hp hsqrt_le]
        rw [← pow_dvd_iff_le_padicVal hp.1 (lcmBlock_pos 0 _), Nat.pow_one]
        have := dvd_lcmBlock (m := 0) (k := isqrt (4 * t)) (i := p) hp.pos hp_sq
        simpa using this
      omega
    · -- `isqrt (4 * t) < p ≤ 2 * t`: then `p ^ 2 > 4 * t`, so `p^s ≤ 4*t → p^s ≤ 2*t`!
      have hp_sq_gt : 4 * t < p * p := by
        have hlt := lt_succ_isqrt_sq (4 * t)
        have : isqrt (4 * t) + 1 ≤ p := by omega
        have : (isqrt (4 * t) + 1) * (isqrt (4 * t) + 1) ≤ p * p := Nat.mul_le_mul this this
        omega
      have h1 : sum1 (fun s => (4 * t) / p ^ s) (4 * t) ≤
          sum1 (fun s => if p ^ s ≤ 2 * t then 1 else 0) (4 * t) +
          sum1 (fun s => t / p ^ s) (4 * t) + sum1 (fun s => (3 * t) / p ^ s) (4 * t) := by
        rw [← sum1_add, ← sum1_add]
        apply sum1_le_sum1
        intro s hs1 _
        have ht_le := hterm_le s hs1
        cases s with
        | zero => omega
        | succ s' =>
          cases s' with
          | zero =>
            rw [Nat.pow_one] at ht_le ⊢
            have h4 : p ≤ 4 * t := by omega
            rw [if_pos h4] at ht_le; rw [if_pos hp_le2]
            exact ht_le
          | succ s'' =>
            have hgt : 4 * t < p ^ (s'' + 2) := by
              have : p ^ 2 ≤ p ^ (s'' + 2) := Nat.pow_le_pow_right hp.pos (by omega)
              rw [Nat.pow_two] at this; omega
            have hnot4 : ¬ (p ^ (s'' + 2) ≤ 4 * t) := by omega
            have hnot2 : ¬ (p ^ (s'' + 2) ≤ 2 * t) := by omega
            simp only [hnot4, hnot2, ↓reduceIte] at ht_le ⊢
            exact ht_le
      omega

theorem prime34_const1 : 243 ^ 24 * 3 ≤ 255 ^ 24 := by decide
theorem prime34_const2 : 2 * 255 ^ 178 < 256 ^ 178 := by decide

theorem linear_lt_256_255 : ∀ t, 3000 ≤ t → (4 * t + 1) * 255 ^ t < 256 ^ t := by
  intro t ht
  have hgen : ∀ d m, m = 3000 + d → (4 * m + 1) * 255 ^ m < 256 ^ m := by
    intro d
    induction d with
    | zero =>
      intro m hm
      have hbase_prod : ∀ (x b c r s rem k : Nat), x < 2 ^ s → b ≤ c → 0 < b →
          2 * b ^ r ≤ c ^ r → r * s + rem = k → x * b ^ k < c ^ k := by
        intro x b c r s rem k hx hbc hb h178 hk
        have h1 : 2 ^ s * b ^ (r * s) ≤ c ^ (r * s) := pow_mul_le_of_base h178
        have hrem : b ^ rem ≤ c ^ rem := Nat.pow_le_pow_left hbc rem
        have hmul : 2 ^ s * b ^ k ≤ c ^ k := by
          rw [← hk, Nat.pow_add b, Nat.pow_add c]
          calc 2 ^ s * (b ^ (r * s) * b ^ rem)
              = (2 ^ s * b ^ (r * s)) * b ^ rem := (Nat.mul_assoc _ _ _).symm
            _ ≤ c ^ (r * s) * c ^ rem := Nat.mul_le_mul h1 hrem
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos hb)) hmul
      exact hbase_prod (4 * m + 1) 255 256 178 16 152 m (by subst hm; decide) (by omega) (by omega)
        (Nat.le_of_lt prime34_const2) (by omega)
    | succ d ih =>
      intro m hm
      have hm_eq : m = (m - 1) + 1 := by omega
      have hprev := ih (m - 1) (by omega)
      have hstep : 255 * (4 * (m - 1 + 1) + 1) ≤ 256 * (4 * (m - 1) + 1) := by omega
      rw [hm_eq, Nat.pow_succ 255, Nat.pow_succ 256]
      calc (4 * (m - 1 + 1) + 1) * (255 ^ (m - 1) * 255)
          = (255 * (4 * (m - 1 + 1) + 1)) * 255 ^ (m - 1) := by
            rw [Nat.mul_comm (255 ^ (m - 1)) 255, ← Nat.mul_assoc, Nat.mul_comm (4 * (m - 1 + 1) + 1) 255]
        _ ≤ (256 * (4 * (m - 1) + 1)) * 255 ^ (m - 1) := Nat.mul_le_mul_right _ hstep
        _ = 256 * ((4 * (m - 1) + 1) * 255 ^ (m - 1)) := Nat.mul_assoc _ _ _
        _ < 256 * 256 ^ (m - 1) := Nat.mul_lt_mul_of_pos_left hprev (by omega)
        _ = 256 ^ (m - 1) * 256 := Nat.mul_comm _ _
  exact hgen (t - 3000) t (by omega)

/-- Large-`t` prime existence in `(3 * t, 4 * t]` for all `t ≥ 3000`. -/
theorem exists_prime_in_three_four_large {t : Nat} (ht : 3000 ≤ t) :
    ∃ p, IsPrime p ∧ 3 * t < p ∧ p ≤ 4 * t := by
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ p, IsPrime p → 3 * t < p → 4 * t < p := by
    intro p hp h1
    by_cases h2 : p ≤ 4 * t
    · exact absurd ⟨p, hp, h1, h2⟩ hno
    · omega
  have hdvd := choose_4t_dvd_of_no_prime (by omega) hno'
  have hle_choose : choose (4 * t) t ≤ lcm0 (isqrt (4 * t)) * lcm0 (2 * t) :=
    Nat.le_of_dvd (Nat.mul_pos (lcmBlock_pos 0 _) (lcmBlock_pos 0 _)) hdvd
  have hsqrt_pos : 1 ≤ isqrt (4 * t) := by
    have : 1 * 1 ≤ 4 * t := by omega
    exact le_isqrt_of_sq_le this
  have hL1 := lcm0_lt_three_pow (isqrt (4 * t)) hsqrt_pos
  have hL2 := lcm0_lt_three_pow (2 * t) (by omega)
  have hsqrt_le : isqrt (4 * t) ≤ t / 24 := by
    -- `(t / 24) * (t / 24) ≥ 4 * t` for `t ≥ 3000`
    have hq : 125 ≤ t / 24 := by omega
    have h1 : 24 * (t / 24) + 23 ≥ t := by
      have := Nat.div_add_mod t 24; have := Nat.mod_lt t (by omega : 0 < 24); omega
    have h2 : 4 * t ≤ (t / 24) * (t / 24) := by
      have : 96 * (t / 24) + 92 ≥ 4 * t := by omega
      have : 125 * (t / 24) ≤ (t / 24) * (t / 24) := Nat.mul_le_mul_right _ hq
      omega
    -- `isqrt (4*t) ≤ t/24` since `(isqrt (4*t))^2 ≤ 4*t ≤ (t/24)^2`
    by_cases h : isqrt (4 * t) ≤ t / 24
    · exact h
    · exfalso
      have hgt : t / 24 + 1 ≤ isqrt (4 * t) := by omega
      have hsq1 : (t / 24 + 1) * (t / 24 + 1) ≤ isqrt (4 * t) * isqrt (4 * t) :=
        Nat.mul_le_mul hgt hgt
      have hsq2 : isqrt (4 * t) * isqrt (4 * t) ≤ 4 * t := isqrt_sq_le (4 * t)
      have hsq3 : (t / 24) * (t / 24) < (t / 24 + 1) * (t / 24 + 1) := by
        rw [Nat.add_mul, Nat.mul_add]; omega
      omega
  have h3pow : 3 ^ (t / 24) * 243 ^ t ≤ 255 ^ t := by
    have hdiv := Nat.div_add_mod t 24
    have h1 : (243 ^ 24 * 3) ^ (t / 24) ≤ (255 ^ 24) ^ (t / 24) :=
      Nat.pow_le_pow_left prime34_const1 (t / 24)
    rw [Nat.mul_pow, ← Nat.pow_mul 243 24 (t / 24), ← Nat.pow_mul 255 24 (t / 24)] at h1
    have h2 : 243 ^ (t % 24) ≤ 255 ^ (t % 24) := Nat.pow_le_pow_left (by omega) (t % 24)
    have h3 := Nat.mul_le_mul h1 h2
    calc 3 ^ (t / 24) * 243 ^ t
        = 3 ^ (t / 24) * 243 ^ (24 * (t / 24) + t % 24) := by rw [hdiv]
      _ = 3 ^ (t / 24) * (243 ^ (24 * (t / 24)) * 243 ^ (t % 24)) := by rw [Nat.pow_add]
      _ = (243 ^ (24 * (t / 24)) * 3 ^ (t / 24)) * 243 ^ (t % 24) := by ac_rfl
      _ ≤ 255 ^ (24 * (t / 24)) * 255 ^ (t % 24) := h3
      _ = 255 ^ (24 * (t / 24) + t % 24) := (Nat.pow_add 255 _ _).symm
      _ = 255 ^ t := by rw [hdiv]
  have h243 : 3 ^ (2 * t) * 27 ^ t = 243 ^ t := by
    have e1 : 3 ^ (2 * t) = 9 ^ t := by
      have : 9 = 3 ^ 2 := by decide
      rw [this, ← Nat.pow_mul]
    rw [e1, ← Nat.mul_pow]
  have hlow := pow256_le_choose_4t t
  have hhigh : (4 * t + 1) * (choose (4 * t) t * 27 ^ t) < 256 ^ t := by
    calc (4 * t + 1) * (choose (4 * t) t * 27 ^ t)
        ≤ (4 * t + 1) * ((3 ^ isqrt (4 * t) * 3 ^ (2 * t)) * 27 ^ t) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
            (Nat.le_trans hle_choose (Nat.mul_le_mul (Nat.le_of_lt hL1) (Nat.le_of_lt hL2))))
      _ = (4 * t + 1) * (3 ^ isqrt (4 * t) * (3 ^ (2 * t) * 27 ^ t)) := by ac_rfl
      _ = (4 * t + 1) * (3 ^ isqrt (4 * t) * 243 ^ t) := by rw [h243]
      _ ≤ (4 * t + 1) * (3 ^ (t / 24) * 243 ^ t) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hsqrt_le))
      _ ≤ (4 * t + 1) * 255 ^ t := Nat.mul_le_mul_left _ h3pow
      _ < 256 ^ t := linear_lt_256_255 t ht
  omega

/-- 27-prime verified ladder covering `(3*t, 4*t]` for all `2 ≤ t < 3000`. -/
def primeLadder34 : List Nat :=
  [7, 11, 13, 19, 23, 31, 43, 59, 79, 107, 139, 181, 241, 317, 421, 563, 751, 997,
   1327, 1759, 2347, 3121, 4159, 5531, 7369, 9817, 13063]

def checkLadder34 : List Nat → Bool
  | [] => true
  | [p] => isPrimeBool p
  | p :: q :: rest =>
    isPrimeBool p && (q ≤ 4 * ((p + 2) / 3)) && checkLadder34 (q :: rest)

theorem checkLadder34_ok : checkLadder34 primeLadder34 = true := by decide

theorem ladder34_covers : ∀ L t, checkLadder34 L = true →
    ∀ p0, L = p0 :: L.tail →
    (p0 ≤ 4 * t) →
    (∃ q ∈ L, 3 * t < q) →
    ∃ p, IsPrime p ∧ 3 * t < p ∧ p ≤ 4 * t := by
  intro L
  induction L with
  | nil => intro t _ p0 h _; simp at h
  | cons a rest ih =>
    intro t hchk p0 hEq hp0 hex
    cases hEq
    by_cases ha : 3 * t < a
    · have ha_prime : isPrimeBool a = true := by
        cases rest with
        | nil => exact hchk
        | cons b rest' =>
          unfold checkLadder34 at hchk
          simp only [Bool.and_eq_true] at hchk
          exact hchk.1.1
      exact ⟨a, isPrime_of_isPrimeBool ha_prime, ha, hp0⟩
    · cases rest with
      | nil =>
        exfalso
        rcases hex with ⟨q, hq, hqt⟩
        simp at hq; subst hq; omega
      | cons b rest' =>
        unfold checkLadder34 at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hb_le : b ≤ 4 * t := by
          have ha_le : a ≤ 3 * t := by omega
          have hdiv : (a + 2) / 3 ≤ t := by omega
          have : 4 * ((a + 2) / 3) ≤ 4 * t := Nat.mul_le_mul_left 4 hdiv
          exact Nat.le_trans hchk.1.2 this
        have hex' : ∃ q ∈ b :: rest', 3 * t < q := by
          rcases hex with ⟨q, hq, hqt⟩
          simp at hq
          rcases hq with rfl | hmem
          · omega
          · exact ⟨q, List.mem_cons.mpr hmem, hqt⟩
        exact ih t hchk.2 b rfl hb_le hex'

/-- **Unconditional Prime in `(3 * t, 4 * t]` (Pure Lean 4.14.0, Zero External Hypotheses):**
    For ALL `t ≥ 2`, there exists a prime `p` with `3 * t < p ≤ 4 * t`. -/
theorem exists_prime_in_three_four {t : Nat} (ht : 2 ≤ t) :
    ∃ p, IsPrime p ∧ 3 * t < p ∧ p ≤ 4 * t := by
  by_cases hlarge : 3000 ≤ t
  · exact exists_prime_in_three_four_large hlarge
  · apply ladder34_covers primeLadder34 t checkLadder34_ok 7 rfl (by omega)
    exact ⟨13063, by decide, by omega⟩

/-- **Bertrand's Postulate (100% Unconditional in Pure Lean 4.14.0):**
    For ALL `n ≥ 1`, there exists a prime `p` with `n < p ≤ 2 * n`. -/
theorem bertrand_postulate {n : Nat} (hn : 1 ≤ n) :
    ∃ p, IsPrime p ∧ n < p ∧ p ≤ 2 * n := by
  by_cases h1 : n = 1
  · subst h1; exact ⟨2, isPrime_of_isPrimeBool (by decide), by omega, by omega⟩
  by_cases h2 : n = 2
  · subst h2; exact ⟨3, isPrime_of_isPrimeBool (by decide), by omega, by omega⟩
  by_cases h3 : n = 3
  · subst h3; exact ⟨5, isPrime_of_isPrimeBool (by decide), by omega, by omega⟩
  by_cases h4 : n = 4
  · subst h4; exact ⟨5, isPrime_of_isPrimeBool (by decide), by omega, by omega⟩
  have hn5 : 5 ≤ n := by omega
  rcases exists_prime_in_three_four (t := (n + 2) / 3) (by omega) with ⟨p, hp, hlt, hle⟩
  exact ⟨p, hp, by omega, by omega⟩

/-- **Unconditional Theorem 1 (`m ≤ 2 * k`):**
    For ALL `k ≥ 1`, `m`, `n` with `n + k ≤ m` and `m ≤ 2 * k`,
    `lcmBlock m k ≠ lcmBlock n k`. -/
theorem erdos677_of_m_le_two_k {k m n : Nat} (hk : 1 ≤ k) (hsep : n + k ≤ m)
    (hle : m ≤ 2 * k) :
    lcmBlock m k ≠ lcmBlock n k := by
  by_cases hm1 : m = 1
  · exact erdos677_of_prime_in_interval (p := 2) (isPrime_of_isPrimeBool (by decide)) hsep (by omega) (by omega)
  by_cases hm2 : m = 2
  · exact erdos677_of_prime_in_interval (p := 3) (isPrime_of_isPrimeBool (by decide)) hsep (by omega) (by omega)
  by_cases hm3 : m = 3
  · exact erdos677_of_prime_in_interval (p := 5) (isPrime_of_isPrimeBool (by decide)) hsep (by omega) (by omega)
  by_cases hm4 : m = 4
  · exact erdos677_of_prime_in_interval (p := 5) (isPrime_of_isPrimeBool (by decide)) hsep (by omega) (by omega)
  by_cases hm7 : m = 7
  · exact erdos677_of_prime_in_interval (p := 11) (isPrime_of_isPrimeBool (by decide)) hsep (by omega) (by omega)
  by_cases hm10 : m = 10
  · exact erdos677_of_prime_in_interval (p := 11) (isPrime_of_isPrimeBool (by decide)) hsep (by omega) (by omega)
  have ht : 2 ≤ (m + 2) / 3 := by omega
  rcases exists_prime_in_three_four ht with ⟨p, hp, hlt, hle_p⟩
  exact erdos677_of_prime_in_interval hp hsep (by omega) (by omega)

/-- **Unconditional Theorem 2 (`m + 8 ≤ 3 * k`, linear slope `c = 3`):**
    For ALL `k ≥ 1`, `m`, `n` with `n + k ≤ m` and `m + 8 ≤ 3 * k`,
    `lcmBlock m k ≠ lcmBlock n k`. -/
theorem erdos677_of_m_le_three_k_sub {k m n : Nat} (hk : 1 ≤ k) (hsep : n + k ≤ m)
    (hle : m + 8 ≤ 3 * k) :
    lcmBlock m k ≠ lcmBlock n k := by
  by_cases hm4 : m < 4
  · exact erdos677_of_m_le_two_k hk hsep (by omega)
  have ht : 2 ≤ (m + 2) / 3 := by omega
  rcases exists_prime_in_three_four ht with ⟨p, hp, hlt, hle_p⟩
  exact erdos677_of_prime_in_interval hp hsep (by omega) (by omega)

/-- **Unconditional Theorem 3 (`n = 0` for ALL `k ≥ 1, m ≥ k`):**
    Combines `erdos677_of_m_le_two_k` and `erdos677_of_m_ge_three_n_plus_two_k`. -/
theorem erdos677_of_n_eq_zero {k m : Nat} (hk : 1 ≤ k) (hm : k ≤ m) :
    lcmBlock m k ≠ lcmBlock 0 k := by
  by_cases h : m ≤ 2 * k
  · exact erdos677_of_m_le_two_k hk (by omega) h
  · exact erdos677_of_m_ge_three_n_plus_two_k hk (by omega)

/-- **Unconditional Theorem 4 (`3 * n + 8 ≤ k` for ALL `m ≥ n + k`):**
    Combines `erdos677_of_m_le_three_k_sub` and `erdos677_of_m_ge_three_n_plus_two_k`. -/
theorem erdos677_of_three_n_plus_eight_le_k {k m n : Nat} (hk : 1 ≤ k) (hsep : n + k ≤ m)
    (hsmall : 3 * n + 8 ≤ k) :
    lcmBlock m k ≠ lcmBlock n k := by
  by_cases h : m + 8 ≤ 3 * k
  · exact erdos677_of_m_le_three_k_sub hk hsep h
  · exact erdos677_of_m_ge_three_n_plus_two_k hk (by omega)

/-! ## Section 6: Baker-Free / RH-Free Reduction Theorems for `m ≤ k^2` (`β ≤ 2`) -/

/-- `(m, m + k]` contains no prime number. -/
def PrimeFreeInterval (m k : Nat) : Prop :=
  ∀ p, IsPrime p → m < p → m + k < p

/-- **Master Unconditional Obstruction Bundle:**
    Any counterexample `(k, m, n)` with `k ≥ 1`, `m ≥ n + k`, `lcmBlock m k = lcmBlock n k`
    MUST simultaneously satisfy all 6 kernel-verified obstructions. -/
theorem counterexample_obstructions {k m n : Nat} (hk : 1 ≤ k) (hsep : n + k ≤ m)
    (heq : lcmBlock m k = lcmBlock n k) :
    PrimeFreeInterval m k ∧
    (∀ p a, IsPrime p → 1 ≤ a → m < p ^ a → p ^ a ≤ m + k → p ^ a ≤ n + k) ∧
    m + k < 3 * (n + k) ∧
    2 * k < m ∧
    3 * k < m + 8 ∧
    1 ≤ n ∧ k < 3 * n + 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hgt
    by_cases hle : p ≤ m + k
    · exact absurd heq (erdos677_of_prime_in_interval hp hsep hgt hle)
    · omega
  · intro p a hp ha h1 h2
    by_cases hgt : n + k < p ^ a
    · exact absurd heq (erdos677_of_prime_pow_in_interval hp ha h1 h2 hgt)
    · omega
  · exact erdos677_ratio_bound_three hk (by omega) heq
  · by_cases h : m ≤ 2 * k
    · exact absurd heq (erdos677_of_m_le_two_k hk hsep h)
    · omega
  · by_cases h : m + 8 ≤ 3 * k
    · exact absurd heq (erdos677_of_m_le_three_k_sub hk hsep h)
    · omega
  · cases n with
    | zero => exact absurd heq (erdos677_of_n_eq_zero hk (by omega))
    | succ _ => exact Nat.succ_pos _
  · by_cases h : 3 * n + 8 ≤ k
    · exact absurd heq (erdos677_of_three_n_plus_eight_le_k hk hsep h)
    · omega

/-- **Baker-Free / RH-Free Reduction for `m ≤ k^2` (`β ≤ 2`):**
    Any counterexample with `m ≤ k * k` forces `(m, m + isqrt m]` to be prime-free. -/
theorem counterexample_le_sq_implies_sqrt_prime_free {k m n : Nat} (hk : 1 ≤ k)
    (hsep : n + k ≤ m) (hsq : m ≤ k * k) (heq : lcmBlock m k = lcmBlock n k) :
    PrimeFreeInterval m (isqrt m) ∧ isqrt m ≤ k := by
  have hsqrt_le : isqrt m ≤ k := by
    by_cases h : isqrt m ≤ k
    · exact h
    · exfalso
      have h1 : k + 1 ≤ isqrt m := by omega
      have h2 : (k + 1) * (k + 1) ≤ isqrt m * isqrt m := Nat.mul_le_mul h1 h1
      have h3 : isqrt m * isqrt m ≤ m := isqrt_sq_le m
      have h4 : k * k < (k + 1) * (k + 1) := by rw [Nat.add_mul, Nat.mul_add]; omega
      omega
  have hpf := (counterexample_obstructions hk hsep heq).1
  refine ⟨?_, hsqrt_le⟩
  intro p hp hgt
  have := hpf p hp hgt
  omega

/-- **Reduction Hook 1 (Explicit `√x` Prime-Gap Theorem → Full `m ≤ k^2` Exclusion):**
    Given a single explicit prime-gap bound `∀ x ≥ x0, ∃ p prime, x < p ≤ x + √x`,
    Erdős #677 holds for ALL `m ≥ x0` with `m ≤ k^2` (`β ≤ 2`). -/
theorem erdos677_of_sqrt_prime_gap {x0 : Nat}
    (hgap : ∀ x, x0 ≤ x → ∃ p, IsPrime p ∧ x < p ∧ p ≤ x + isqrt x)
    {k m n : Nat} (hk : 1 ≤ k) (hsep : n + k ≤ m) (hm : x0 ≤ m) (hsq : m ≤ k * k) :
    lcmBlock m k ≠ lcmBlock n k := by
  intro heq
  rcases counterexample_le_sq_implies_sqrt_prime_free hk hsep hsq heq with ⟨hpf, _⟩
  rcases hgap m hm with ⟨p, hp, h1, h2⟩
  have h3 := hpf p hp h1
  omega

/-- **Reduction Hook 2 (Dusart Short-Interval Prime Bound → Linear Range `m ≤ c * k`):**
    Given a single explicit Dusart bound `∀ x ≥ x0, ∃ p prime, x < p ≤ x + x / c`,
    Erdős #677 holds for ALL `m ≥ x0` with `m ≤ c * k`. -/
theorem erdos677_of_dusart_short_interval {x0 c : Nat} (hc : 1 ≤ c)
    (hdusart : ∀ x, x0 ≤ x → ∃ p, IsPrime p ∧ x < p ∧ p ≤ x + x / c)
    {k m n : Nat} (hsep : n + k ≤ m) (hm : x0 ≤ m) (hle : m ≤ c * k) :
    lcmBlock m k ≠ lcmBlock n k := by
  rcases hdusart m hm with ⟨p, hp, h1, h2⟩
  have hdiv : m / c ≤ k := by
    have h1' : m / c ≤ (c * k) / c := div_le_div_right_nat hle
    rwa [Nat.mul_div_right k (by omega)] at h1'
  exact erdos677_of_prime_in_interval hp hsep h1 (by omega)

end Erdos677LowerBeta
