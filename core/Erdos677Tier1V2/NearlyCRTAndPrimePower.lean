/-
  Erdős Problem #677: Nearly-CRT Shifts & Prime-Power Shifts
  Pure `Init`-only Lean 4.14.0 (zero Mathlib, zero sorry, zero custom axioms, zero native_decide).
-/

namespace Erdos677NearlyCRT

/-! ## Section 1: Basic Divisibility, Primes, and p-adic Valuation -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1
theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
theorem IsPrime.ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 := Nat.ne_of_gt hp.pos
theorem IsPrime.ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by
  have := hp.1; omega

theorem isPrime_two : IsPrime 2 := by
  refine ⟨Nat.le_refl 2, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  match d with
  | 0 => exact absurd hd (by decide)
  | 1 => exact Or.inl rfl
  | 2 => exact Or.inr rfl
  | _ + 3 => omega

theorem le_of_mul_le_mul_right_nat {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c] at h
  exact Nat.le_of_mul_le_mul_left h hc

theorem dvd_of_dvd_add_left_nat {a b c : Nat} (hb : a ∣ b) (hab : a ∣ b + c) : a ∣ c := by
  have h := Nat.dvd_sub (Nat.le_add_right b c) hab hb
  rwa [Nat.add_sub_cancel_left] at h

theorem dvd_of_dvd_add_right_nat {a b c : Nat} (hc : a ∣ c) (hab : a ∣ b + c) : a ∣ b := by
  rw [Nat.add_comm] at hab
  exact dvd_of_dvd_add_left_nat hc hab

theorem div_pos_of_le {a b : Nat} (hb : 0 < b) (hle : b ≤ a) : 0 < a / b := by
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a hb
  by_cases hz : a / b = 0
  · rw [hz, Nat.mul_zero, Nat.zero_add] at h1; omega
  · exact Nat.pos_of_ne_zero hz

theorem div_le_div_right_nat {a b c : Nat} (h : a ≤ b) : a / c ≤ b / c := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hcpos : 0 < c := Nat.pos_of_ne_zero hc
    have h1 := Nat.div_add_mod a c
    have h2 := Nat.div_add_mod b c
    have hm1 := Nat.mod_lt a hcpos
    have hm2 := Nat.mod_lt b hcpos
    by_cases hgt : b / c < a / c
    · exfalso
      have hmul : c * (b / c + 1) ≤ c * (a / c) := Nat.mul_le_mul_left c hgt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · omega

theorem gcd_eq_one_or_dvd_of_prime {p a : Nat} (hp : IsPrime p) :
    Nat.gcd p a = 1 ∨ p ∣ a := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | hp'
  · exact Or.inl h1
  · right
    rw [← hp']
    exact Nat.gcd_dvd_right p a

theorem dvd_mul_of_coprime {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) :
    a ∣ c := by
  have h1 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd (Nat.dvd_mul_right a c) hdvd
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h1
  exact h1

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases gcd_eq_one_or_dvd_of_prime hp (a := a) with hcop | ha
  · exact Or.inr (dvd_mul_of_coprime hcop h)
  · exact Or.inl ha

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

theorem coprime_of_primes_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.gcd p q = 1 := by
  rcases gcd_eq_one_or_dvd_of_prime hp (a := q) with h1 | hd
  · exact h1
  · rcases hq.2 p hd with hp1 | hpq
    · exact absurd hp1 hp.ne_one
    · exact absurd hpq hne

theorem coprime_mul_left {a b c : Nat} (ha : Nat.gcd a c = 1) (hb : Nat.gcd b c = 1) :
    Nat.gcd (a * b) c = 1 := by
  have hd : Nat.gcd (a * b) c ∣ a * b := Nat.gcd_dvd_left (a * b) c
  have hc : Nat.gcd (a * b) c ∣ c := Nat.gcd_dvd_right (a * b) c
  have hcop_a : Nat.gcd (Nat.gcd (a * b) c) a = 1 := by
    have h1 : Nat.gcd (Nat.gcd (a * b) c) a ∣ c := Nat.dvd_trans (Nat.gcd_dvd_left _ _) hc
    have h2 : Nat.gcd (Nat.gcd (a * b) c) a ∣ a := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (Nat.gcd (a * b) c) a ∣ Nat.gcd a c := Nat.dvd_gcd h2 h1
    rw [ha] at h3
    exact Nat.eq_one_of_dvd_one h3
  have hdb : Nat.gcd (a * b) c ∣ b := dvd_mul_of_coprime hcop_a hd
  have hbc : Nat.gcd (a * b) c ∣ Nat.gcd b c := Nat.dvd_gcd hdb hc
  rw [hb] at hbc
  exact Nat.eq_one_of_dvd_one hbc

theorem coprime_pow_left {a b k : Nat} (h : Nat.gcd a b = 1) : Nat.gcd (a ^ k) b = 1 := by
  induction k with
  | zero => simp [Nat.pow_zero]
  | succ k ih =>
    rw [Nat.pow_succ]
    exact coprime_mul_left ih h

theorem coprime_pow_right {a b k : Nat} (h : Nat.gcd a b = 1) : Nat.gcd a (b ^ k) = 1 := by
  rw [Nat.gcd_comm]
  exact coprime_pow_left (by rw [Nat.gcd_comm]; exact h)

theorem IsPrime.pow_dvd_mul_of_not_dvd {p a b j : Nat} (hp : IsPrime p)
    (hna : ¬ p ∣ a) (h : p ^ j ∣ a * b) : p ^ j ∣ b := by
  have hcop : Nat.gcd p a = 1 := by
    rcases gcd_eq_one_or_dvd_of_prime hp (a := a) with h1 | h2
    · exact h1
    · exact absurd h2 hna
  exact dvd_mul_of_coprime (coprime_pow_left hcop) h

private def findSmallestPrimeDiv (n d : Nat) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hnd : ∀ x, 2 ≤ x → x < d → ¬ x ∣ n) : { p : Nat // IsPrime p ∧ p ∣ n } :=
  if hlt : d < n then
    if hdiv : d ∣ n then
      ⟨d, ⟨hd, fun e he => by
        have hed : e ≤ d := Nat.le_of_dvd (by omega) he
        by_cases he0 : e = 0
        · subst he0; simp at he; omega
        · by_cases he1 : e = 1
          · exact Or.inl he1
          · by_cases hed' : e = d
            · exact Or.inr hed'
            · exact absurd (Nat.dvd_trans he hdiv) (hnd e (by omega) (by omega))⟩, hdiv⟩
    else
      findSmallestPrimeDiv n (d + 1) hn (by omega) (fun x hx1 hx2 => by
        by_cases hxd : x = d
        · subst hxd; exact hdiv
        · exact hnd x hx1 (by omega))
  else
    ⟨n, ⟨hn, fun e he => by
      have hen : e ≤ n := Nat.le_of_dvd (by omega) he
      by_cases he0 : e = 0
      · subst he0; simp at he; omega
      · by_cases he1 : e = 1
        · exact Or.inl he1
        · by_cases hen' : e = n
          · exact Or.inr hen'
          · exact absurd he (hnd e (by omega) (by omega))⟩, Nat.dvd_refl n⟩
termination_by n - d

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n :=
  let ⟨p, hp⟩ := findSmallestPrimeDiv n 2 hn (Nat.le_refl 2) (fun _ h1 h2 => by omega)
  ⟨p, hp⟩

def padicVal (p n : Nat) : Nat :=
  if h : 2 ≤ p ∧ 0 < n ∧ p ∣ n then
    1 + padicVal p (n / p)
  else
    0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2.1 (Nat.lt_of_lt_of_le (by decide) h.1)

theorem padicVal_eq_zero_of_not_dvd {p n : Nat} (hnd : ¬ p ∣ n) : padicVal p n = 0 := by
  unfold padicVal
  split
  · next h => exact absurd h.2.2 hnd
  · rfl

theorem padicVal_one (p : Nat) : padicVal p 1 = 0 := by
  unfold padicVal
  split
  · next h =>
    have := Nat.le_of_dvd (by decide) h.2.2
    omega
  · rfl

theorem padicVal_step {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) (hd : p ∣ n) :
    padicVal p n = 1 + padicVal p (n / p) := by
  conv => lhs; unfold padicVal
  simp [hp, hn, hd]

theorem padicVal_mul_self {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    padicVal p (p * n) = 1 + padicVal p n := by
  have hpos : 0 < p * n := Nat.mul_pos (by omega) hn
  rw [padicVal_step hp hpos (Nat.dvd_mul_right p n)]
  rw [Nat.mul_div_right n (by omega)]

theorem pow_padicVal_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    p ^ padicVal p n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : p ∣ n
    · rw [padicVal_step hp hn hd, Nat.add_comm, Nat.pow_succ]
      have hdiv_pos : 0 < n / p := div_pos_of_le (by omega) (Nat.le_of_dvd hn hd)
      have hdiv_lt : n / p < n := Nat.div_lt_self hn (by omega)
      have ih' := ih (n / p) hdiv_lt hdiv_pos
      have hm := Nat.mul_dvd_mul_right ih' p
      rwa [Nat.div_mul_cancel hd] at hm
    · rw [padicVal_eq_zero_of_not_dvd hd, Nat.pow_zero]
      exact Nat.one_dvd n

theorem not_pow_succ_padicVal_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    ¬ (p ^ (padicVal p n + 1) ∣ n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : p ∣ n
    · rw [padicVal_step hp hn hd]
      intro hdiv
      have hdiv_pos : 0 < n / p := div_pos_of_le (by omega) (Nat.le_of_dvd hn hd)
      have hdiv_lt : n / p < n := Nat.div_lt_self hn (by omega)
      have h1 : p ^ (padicVal p (n / p) + 1) * p ∣ (n / p) * p := by
        rw [Nat.div_mul_cancel hd]
        have heq : 1 + padicVal p (n / p) + 1 = (padicVal p (n / p) + 1) + 1 := by omega
        rw [heq, Nat.pow_succ] at hdiv
        exact hdiv
      have h2 : p ^ (padicVal p (n / p) + 1) ∣ n / p :=
        Nat.dvd_of_mul_dvd_mul_right (by omega) h1
      exact ih (n / p) hdiv_lt hdiv_pos h2
    · rw [padicVal_eq_zero_of_not_dvd hd]
      simp [Nat.pow_one]
      exact hd

theorem pow_dvd_iff_le_padicVal {p n j : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    p ^ j ∣ n ↔ j ≤ padicVal p n := by
  constructor
  · intro hdvd
    by_cases hle : j ≤ padicVal p n
    · exact hle
    · have hlt : padicVal p n + 1 ≤ j := by omega
      have hpow : p ^ (padicVal p n + 1) ∣ p ^ j := Nat.pow_dvd_pow p hlt
      exact absurd (Nat.dvd_trans hpow hdvd) (not_pow_succ_padicVal_dvd hp hn)
  · intro hle
    exact Nat.dvd_trans (Nat.pow_dvd_pow p hle) (pow_padicVal_dvd hp hn)

theorem padicVal_pow {p k : Nat} (hp : 2 ≤ p) : padicVal p (p ^ k) = k := by
  induction k with
  | zero => simp [Nat.pow_zero, padicVal_one]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    rw [padicVal_mul_self hp (Nat.pow_pos (by omega))]
    omega

theorem padicVal_self {p : Nat} (hp : 2 ≤ p) : padicVal p p = 1 := by
  have := padicVal_pow (k := 1) hp
  simpa [Nat.pow_one] using this

theorem padicVal_le_of_dvd {p a b : Nat} (hp : 2 ≤ p) (hb : 0 < b) (hd : a ∣ b) :
    padicVal p a ≤ padicVal p b := by
  by_cases ha : a = 0
  · subst ha; simp at hd; omega
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
    exact (pow_dvd_iff_le_padicVal hp hb).mp (Nat.dvd_trans (pow_padicVal_dvd hp ha_pos) hd)

theorem padicVal_mul {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    padicVal p (a * b) = padicVal p a + padicVal p b := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hge : padicVal p a + padicVal p b ≤ padicVal p (a * b) := by
    rw [← pow_dvd_iff_le_padicVal hp.two_le hab, Nat.pow_add]
    exact Nat.mul_dvd_mul (pow_padicVal_dvd hp.two_le ha) (pow_padicVal_dvd hp.two_le hb)
  have hle : padicVal p (a * b) ≤ padicVal p a + padicVal p b := by
    by_cases hgt : padicVal p a + padicVal p b < padicVal p (a * b)
    · exfalso
      have h1 : p ^ (padicVal p a + padicVal p b + 1) ∣ a * b :=
        (pow_dvd_iff_le_padicVal hp.two_le hab).mpr hgt
      have hda := pow_padicVal_dvd hp.two_le ha
      have hdb := pow_padicVal_dvd hp.two_le hb
      have hna_s := not_pow_succ_padicVal_dvd hp.two_le ha
      have hnb_s := not_pow_succ_padicVal_dvd hp.two_le hb
      generalize padicVal p a = va at h1 hda hna_s
      generalize padicVal p b = vb at h1 hdb hnb_s
      rcases hda with ⟨a', ha'⟩
      rcases hdb with ⟨b', hb'⟩
      have hna' : ¬ p ∣ a' := by
        intro hpa'
        apply hna_s
        rw [ha', Nat.pow_succ]
        exact Nat.mul_dvd_mul_left (p ^ va) hpa'
      have hnb' : ¬ p ∣ b' := by
        intro hpb'
        apply hnb_s
        rw [hb', Nat.pow_succ]
        exact Nat.mul_dvd_mul_left (p ^ vb) hpb'
      have hrew : a * b = p ^ (va + vb) * (a' * b') := by
        rw [ha', hb', Nat.pow_add]
        ac_rfl
      rw [hrew, Nat.pow_succ] at h1
      have h3 : p ∣ a' * b' := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp.pos) h1
      rcases hp.dvd_mul h3 with h4 | h5
      · exact hna' h4
      · exact hnb' h5
    · omega
  omega

theorem padicVal_pow_prime_ne {p q k : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    padicVal p (q ^ k) = 0 := by
  apply padicVal_eq_zero_of_not_dvd
  intro hd
  have hq' := hp.dvd_pow hd
  rcases hq.2 p hq' with h1 | h2
  · exact hp.ne_one h1
  · exact hne h2

theorem padicVal_prime_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    padicVal p q = 0 := by
  have := padicVal_pow_prime_ne (k := 1) hp hq hne
  simpa [Nat.pow_one] using this

theorem dvd_iff_forall_prime_padicVal_le {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    a ∣ b ↔ ∀ p, IsPrime p → padicVal p a ≤ padicVal p b := by
  constructor
  · intro hd p hp
    exact padicVal_le_of_dvd hp.two_le hb hd
  · intro hall
    induction a using Nat.strongRecOn generalizing b with
    | ind a ih =>
      by_cases ha1 : a = 1
      · subst ha1; exact Nat.one_dvd b
      · have ha2 : 2 ≤ a := by omega
        rcases exists_prime_dvd ha2 with ⟨p, hp, hpa⟩
        have hv_a : 1 ≤ padicVal p a := by
          rw [← pow_dvd_iff_le_padicVal hp.two_le ha, Nat.pow_one]
          exact hpa
        have hv_b : 1 ≤ padicVal p b := Nat.le_trans hv_a (hall p hp)
        have hpb : p ∣ b := by
          rw [← Nat.pow_one p]
          exact (pow_dvd_iff_le_padicVal hp.two_le hb).mpr hv_b
        have ha'_pos : 0 < a / p := div_pos_of_le hp.pos (Nat.le_of_dvd ha hpa)
        have hb'_pos : 0 < b / p := div_pos_of_le hp.pos (Nat.le_of_dvd hb hpb)
        have ha'_lt : a / p < a := Nat.div_lt_self ha (by have := hp.two_le; omega)
        have hstep : a / p ∣ b / p := by
          apply ih (a / p) ha'_lt ha'_pos hb'_pos
          intro q hq
          have ha_eq : padicVal q a = padicVal q (a / p) + padicVal q p := by
            have := padicVal_mul hq ha'_pos hp.pos
            rw [Nat.div_mul_cancel hpa] at this
            exact this
          have hb_eq : padicVal q b = padicVal q (b / p) + padicVal q p := by
            have := padicVal_mul hq hb'_pos hp.pos
            rw [Nat.div_mul_cancel hpb] at this
            exact this
          have hqle := hall q hq
          omega
        have hm := Nat.mul_dvd_mul_right hstep p
        rwa [Nat.div_mul_cancel hpa, Nat.div_mul_cancel hpb] at hm

theorem eq_of_forall_prime_padicVal_eq {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p, IsPrime p → padicVal p a = padicVal p b) : a = b := by
  have hab : a ∣ b := (dvd_iff_forall_prime_padicVal_le ha hb).mpr (fun p hp => Nat.le_of_eq (h p hp))
  have hba : b ∣ a := (dvd_iff_forall_prime_padicVal_le hb ha).mpr (fun p hp => Nat.le_of_eq (h p hp).symm)
  exact Nat.dvd_antisymm hab hba

theorem lcm_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < Nat.lcm a b := by
  unfold Nat.lcm
  have hgcd : Nat.gcd a b ≤ a := Nat.gcd_le_left b ha
  have hmul : Nat.gcd a b ≤ a * b := Nat.le_trans hgcd (Nat.le_mul_of_pos_right a hb)
  exact div_pos_of_le (Nat.gcd_pos_of_pos_left b ha) hmul

theorem pow_dvd_lcm_iff {p j a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    p ^ j ∣ Nat.lcm a b ↔ p ^ j ∣ a ∨ p ^ j ∣ b := by
  constructor
  · intro hdvd
    by_cases hle : padicVal p a ≤ padicVal p b
    · right
      have hgcd_v : padicVal p (Nat.gcd a b) = padicVal p a := by
        apply Nat.le_antisymm
        · exact padicVal_le_of_dvd hp.two_le ha (Nat.gcd_dvd_left a b)
        · rw [← pow_dvd_iff_le_padicVal hp.two_le (Nat.gcd_pos_of_pos_left b ha)]
          exact Nat.dvd_gcd (pow_padicVal_dvd hp.two_le ha)
            (Nat.dvd_trans (Nat.pow_dvd_pow p hle) (pow_padicVal_dvd hp.two_le hb))
      have hmul_eq : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
      have hlcm_pos := lcm_pos ha hb
      have hval_eq : padicVal p (Nat.gcd a b) + padicVal p (Nat.lcm a b) = padicVal p a + padicVal p b := by
        rw [← padicVal_mul hp (Nat.gcd_pos_of_pos_left b ha) hlcm_pos, hmul_eq, padicVal_mul hp ha hb]
      have hlcm_v : padicVal p (Nat.lcm a b) = padicVal p b := by omega
      have hj : j ≤ padicVal p (Nat.lcm a b) := (pow_dvd_iff_le_padicVal hp.two_le hlcm_pos).mp hdvd
      exact (pow_dvd_iff_le_padicVal hp.two_le hb).mpr (by omega)
    · left
      have hge : padicVal p b ≤ padicVal p a := by omega
      have hgcd_v : padicVal p (Nat.gcd a b) = padicVal p b := by
        apply Nat.le_antisymm
        · exact padicVal_le_of_dvd hp.two_le hb (Nat.gcd_dvd_right a b)
        · rw [← pow_dvd_iff_le_padicVal hp.two_le (Nat.gcd_pos_of_pos_left b ha)]
          exact Nat.dvd_gcd
            (Nat.dvd_trans (Nat.pow_dvd_pow p hge) (pow_padicVal_dvd hp.two_le ha))
            (pow_padicVal_dvd hp.two_le hb)
      have hmul_eq : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
      have hlcm_pos := lcm_pos ha hb
      have hval_eq : padicVal p (Nat.gcd a b) + padicVal p (Nat.lcm a b) = padicVal p a + padicVal p b := by
        rw [← padicVal_mul hp (Nat.gcd_pos_of_pos_left b ha) hlcm_pos, hmul_eq, padicVal_mul hp ha hb]
      have hlcm_v : padicVal p (Nat.lcm a b) = padicVal p a := by omega
      have hj : j ≤ padicVal p (Nat.lcm a b) := (pow_dvd_iff_le_padicVal hp.two_le hlcm_pos).mp hdvd
      exact (pow_dvd_iff_le_padicVal hp.two_le ha).mpr (by omega)
  · intro hor
    rcases hor with h1 | h2
    · exact Nat.dvd_trans h1 (Nat.dvd_lcm_left a b)
    · exact Nat.dvd_trans h2 (Nat.dvd_lcm_right a b)

theorem padicVal_lcm {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    padicVal p (Nat.lcm a b) = max (padicVal p a) (padicVal p b) := by
  have hlcm := lcm_pos ha hb
  apply Nat.le_antisymm
  · have h1 : p ^ padicVal p (Nat.lcm a b) ∣ Nat.lcm a b := pow_padicVal_dvd hp.two_le hlcm
    rcases (pow_dvd_lcm_iff hp ha hb).mp h1 with h2 | h3
    · exact Nat.le_trans ((pow_dvd_iff_le_padicVal hp.two_le ha).mp h2) (Nat.le_max_left _ _)
    · exact Nat.le_trans ((pow_dvd_iff_le_padicVal hp.two_le hb).mp h3) (Nat.le_max_right _ _)
  · apply Nat.max_le.mpr
    exact ⟨padicVal_le_of_dvd hp.two_le hlcm (Nat.dvd_lcm_left a b),
           padicVal_le_of_dvd hp.two_le hlcm (Nat.dvd_lcm_right a b)⟩

/-! ## Section 2: Product Blocks, LCM Blocks, Multiple Counts, and Universal Valuation Spectrum -/

def prodBlock (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prodBlock n k * (n + k + 1)

def lcmBlock (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.lcm (lcmBlock n k) (n + k + 1)

def L0 (k : Nat) : Nat := lcmBlock 0 k

theorem prodBlock_pos (n k : Nat) : 0 < prodBlock n k := by
  induction k with
  | zero => simp [prodBlock]
  | succ k ih => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem lcmBlock_pos (n k : Nat) : 0 < lcmBlock n k := by
  induction k with
  | zero => simp [lcmBlock]
  | succ k ih => exact lcm_pos ih (Nat.succ_pos _)

theorem L0_pos (k : Nat) : 0 < L0 k := lcmBlock_pos 0 k

theorem prodBlock_lt_of_lt {n m k : Nat} (hk : 1 ≤ k) (hnm : n < m) :
    prodBlock n k < prodBlock m k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold prodBlock
    cases k with
    | zero =>
      simp only [prodBlock, Nat.one_mul]
      omega
    | succ k' =>
      have h1 := ih (by omega)
      have h2 : n + (k' + 1) + 1 < m + (k' + 1) + 1 := by omega
      exact Nat.mul_lt_mul_of_lt_of_le' h1 (Nat.le_of_lt h2) (Nat.succ_pos _)

theorem dvd_lcmBlock {n k i : Nat} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (n + i) ∣ lcmBlock n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold lcmBlock
    by_cases heq : i = k + 1
    · subst heq
      have hrew : n + (k + 1) = n + k + 1 := by omega
      rw [hrew]
      exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem dvd_L0 {k i : Nat} (hi1 : 1 ≤ i) (hik : i ≤ k) : i ∣ L0 k := by
  have := dvd_lcmBlock (n := 0) hi1 hik
  simpa [L0] using this

theorem pow_dvd_lcmBlock_iff {p j n k : Nat} (hp : IsPrime p) (hj : 1 ≤ j) :
    p ^ j ∣ lcmBlock n k ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ p ^ j ∣ (n + i) := by
  induction k with
  | zero =>
    constructor
    · intro hd
      have hle : p ^ j ≤ 1 := Nat.le_of_dvd (by decide) hd
      have h2 : 2 ≤ p ^ j := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (Nat.pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
      omega
    · rintro ⟨i, h1, h2, _⟩; omega
  | succ k ih =>
    unfold lcmBlock
    rw [pow_dvd_lcm_iff hp (lcmBlock_pos n k) (Nat.succ_pos _)]
    constructor
    · rintro (h1 | h2)
      · rcases ih.mp h1 with ⟨i, hi1, hik, hd⟩
        exact ⟨i, hi1, by omega, hd⟩
      · exact ⟨k + 1, by omega, Nat.le_refl _, by simpa [Nat.add_assoc] using h2⟩
    · rintro ⟨i, hi1, hik, hd⟩
      by_cases heq : i = k + 1
      · subst heq; exact Or.inr (by simpa [Nat.add_assoc] using hd)
      · exact Or.inl (ih.mpr ⟨i, hi1, by omega, hd⟩)

theorem pow_succ_lt_iff_le_padicVal_L0 {p k j : Nat} (hp : IsPrime p) (hk : 1 ≤ k) :
    p ^ (j + 1) < k ↔ j + 1 ≤ padicVal p (L0 (k - 1)) := by
  rw [← pow_dvd_iff_le_padicVal hp.two_le (L0_pos (k - 1))]
  unfold L0
  rw [pow_dvd_lcmBlock_iff hp (by omega)]
  constructor
  · intro hlt
    exact ⟨p ^ (j + 1), Nat.pow_pos hp.pos, by omega, by rw [Nat.zero_add]; exact Nat.dvd_refl _⟩
  · rintro ⟨i, hi1, hik, hd⟩
    simp only [Nat.zero_add] at hd
    have hle : p ^ (j + 1) ≤ i := Nat.le_of_dvd hi1 hd
    omega

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih]; omega

theorem sumRange_le_sumRange {f g : Nat → Nat} (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (Nat.lt_succ_self n))

def multCount (n k a : Nat) : Nat :=
  (n + k) / a - n / a

theorem multCount_step (n k a : Nat) (ha : 0 < a) :
    multCount n (k + 1) a = multCount n k a + (if a ∣ (n + k + 1) then 1 else 0) := by
  unfold multCount
  have h1 : n / a ≤ (n + k) / a := div_le_div_right_nat (by omega)
  have h2 : (n + (k + 1)) / a = (n + k) / a + (if a ∣ (n + k + 1) then 1 else 0) := by
    have hrew : n + (k + 1) = (n + k) + 1 := by omega
    rw [hrew]
    by_cases hd : a ∣ (n + k + 1)
    · simp only [hd, ↓reduceIte]
      rcases hd with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        cases q with
        | zero => simp at hq
        | succ q' => exact Nat.succ_pos q'
      have hleft : (n + k + 1) / a = q := by rw [hq, Nat.mul_div_right q ha]
      have hright : (n + k) / a = q - 1 := by
        have hnk : n + k = a * (q - 1) + (a - 1) := by
          have : a * q = a * (q - 1) + a := by
            cases q with
            | zero => omega
            | succ q' => simp [Nat.mul_succ]
          omega
        rw [hnk, Nat.mul_add_div ha, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      omega
    · simp only [hd, ↓reduceIte, Nat.add_zero]
      have hmod : (n + k + 1) % a ≠ 0 := by
        intro hz; exact hd (Nat.dvd_of_mod_eq_zero hz)
      have hlt : (n + k) % a + 1 < a := by
        have hlt1 : (n + k) % a < a := Nat.mod_lt _ ha
        by_cases heq : (n + k) % a + 1 = a
        · exfalso
          apply hmod
          have := Nat.div_add_mod (n + k) a
          have hdiv : n + k + 1 = a * ((n + k) / a + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [hdiv, Nat.mul_mod_right]
        · omega
      have heq2 : n + k + 1 = a * ((n + k) / a) + ((n + k) % a + 1) := by
        have := Nat.div_add_mod (n + k) a; omega
      rw [heq2, Nat.mul_add_div ha, Nat.div_eq_of_lt hlt, Nat.add_zero]
  omega

theorem padicVal_eq_sum_dvd {p x B : Nat} (hp : 2 ≤ p) (hx : 0 < x) (hB : padicVal p x ≤ B) :
    padicVal p x = sumRange (fun j => if p ^ (j + 1) ∣ x then 1 else 0) B := by
  induction B with
  | zero =>
    have : padicVal p x = 0 := by omega
    simp [this, sumRange]
  | succ B ih =>
    simp only [sumRange]
    by_cases hle : padicVal p x ≤ B
    · have hnd : ¬ p ^ (B + 1) ∣ x := by
        rw [pow_dvd_iff_le_padicVal hp hx]; omega
      simp [hnd, ih hle]
    · have heq : padicVal p x = B + 1 := by omega
      have hd : p ^ (B + 1) ∣ x := (pow_dvd_iff_le_padicVal hp hx).mpr (by omega)
      simp only [hd, ↓reduceIte]
      have hall : ∀ j, j < B → (if p ^ (j + 1) ∣ x then 1 else 0) = 1 := by
        intro j hj
        have hd' : p ^ (j + 1) ∣ x := (pow_dvd_iff_le_padicVal hp hx).mpr (by omega)
        simp [hd']
      have hsum : sumRange (fun j => if p ^ (j + 1) ∣ x then 1 else 0) B = B := by
        clear ih hd heq hle hB
        induction B with
        | zero => rfl
        | succ B' ih' =>
          simp only [sumRange]
          rw [ih' (fun j hj => hall j (by omega)), hall B' (Nat.lt_succ_self B')]
      omega

theorem padicVal_prodBlock_eq_sum_multCount {p n k B : Nat} (hp : IsPrime p)
    (hB : padicVal p (lcmBlock n k) ≤ B) :
    padicVal p (prodBlock n k) = sumRange (fun j => multCount n k (p ^ (j + 1))) B := by
  induction k with
  | zero =>
    simp only [prodBlock, padicVal_one]
    have hzero : ∀ B', sumRange (fun j => multCount n 0 (p ^ (j + 1))) B' = 0 := by
      intro B'
      induction B' with
      | zero => rfl
      | succ B' ih' =>
        simp only [sumRange, ih', Nat.zero_add]
        simp [multCount]
    exact (hzero B).symm
  | succ k ih =>
    have hle_k : padicVal p (lcmBlock n k) ≤ B := by
      have := padicVal_le_of_dvd hp.two_le (lcmBlock_pos n (k + 1))
        (Nat.dvd_lcm_left (lcmBlock n k) (n + k + 1))
      exact Nat.le_trans this hB
    have hle_last : padicVal p (n + k + 1) ≤ B := by
      have := padicVal_le_of_dvd hp.two_le (lcmBlock_pos n (k + 1))
        (Nat.dvd_lcm_right (lcmBlock n k) (n + k + 1))
      exact Nat.le_trans this hB
    unfold prodBlock
    rw [padicVal_mul hp (prodBlock_pos n k) (Nat.succ_pos _)]
    rw [ih hle_k, padicVal_eq_sum_dvd hp.two_le (Nat.succ_pos _) hle_last]
    rw [← sumRange_add]
    congr 1
    funext j
    exact (multCount_step n k (p ^ (j + 1)) (Nat.pow_pos hp.pos)).symm

theorem multCount_bounds (n k a : Nat) (ha : 0 < a) :
    k / a ≤ multCount n k a ∧ multCount n k a ≤ k / a + 1 := by
  unfold multCount
  have h1 := Nat.div_add_mod n a
  have h2 := Nat.div_add_mod k a
  have hm1 : n % a < a := Nat.mod_lt n ha
  have hm2 : k % a < a := Nat.mod_lt k ha
  have hnk : n + k = a * (n / a + k / a) + (n % a + k % a) := by
    rw [Nat.mul_add]; omega
  have hdiv : (n + k) / a = n / a + (k / a + (n % a + k % a) / a) := by
    rw [hnk, Nat.mul_add_div ha, Nat.add_assoc]
  have hrem : (n % a + k % a) / a ≤ 1 := by
    have hlt2 : n % a + k % a < a * 2 := by omega
    have hle : (n % a + k % a) / a < 2 := Nat.div_lt_of_lt_mul hlt2
    omega
  rw [hdiv, Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left hrem _⟩

theorem multCount_diff_le_one (m n k a : Nat) (ha : 0 < a) :
    multCount m k a ≤ multCount n k a + 1 := by
  have hm := multCount_bounds m k a ha
  have hn := multCount_bounds n k a ha
  omega

theorem multCount_eq_of_dvd_k {n k a : Nat} (ha : 0 < a) (hd : a ∣ k) :
    multCount n k a = k / a := by
  unfold multCount
  rcases hd with ⟨q, hq⟩
  subst hq
  rw [Nat.add_comm, Nat.mul_add_div ha, Nat.mul_div_right q ha]
  omega

theorem multCount_eq_of_dvd_diff {m n k a : Nat} (ha : 0 < a) (hnm : n ≤ m) (hd : a ∣ (m - n)) :
    multCount m k a = multCount n k a := by
  unfold multCount
  rcases hd with ⟨q, hq⟩
  have hm : m = a * q + n := by omega
  have hmk : m + k = a * q + (n + k) := by omega
  rw [hmk, hm, Nat.mul_add_div ha, Nat.mul_add_div ha]
  omega

theorem multCount_le_one_of_ge {n k a : Nat} (ha : 0 < a) (hge : k ≤ a) :
    multCount n k a ≤ 1 := by
  have hb := multCount_bounds n k a ha
  by_cases heq : k = a
  · subst heq
    have := multCount_eq_of_dvd_k (n := n) ha (Nat.dvd_refl k)
    rw [Nat.div_self ha] at this
    omega
  · have hdiv : k / a = 0 := Nat.div_eq_of_lt (by omega)
    omega

theorem multCount_pos_iff_exists_dvd {n k a : Nat} (ha : 0 < a) :
    0 < multCount n k a ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ a ∣ (n + i) := by
  induction k with
  | zero =>
    simp [multCount]
    intro i h1 h2; omega
  | succ k ih =>
    rw [multCount_step n k a ha]
    constructor
    · intro hpos
      by_cases hd : a ∣ (n + k + 1)
      · exact ⟨k + 1, by omega, Nat.le_refl _, by simpa [Nat.add_assoc] using hd⟩
      · simp only [hd, ↓reduceIte, Nat.add_zero] at hpos
        rcases ih.mp hpos with ⟨i, hi1, hik, hdi⟩
        exact ⟨i, hi1, by omega, hdi⟩
    · rintro ⟨i, hi1, hik, hdi⟩
      by_cases heq : i = k + 1
      · subst heq
        have hd : a ∣ (n + k + 1) := by simpa [Nat.add_assoc] using hdi
        simp [hd]
      · have hpos := ih.mpr ⟨i, hi1, by omega, hdi⟩
        omega

theorem multCount_eq_of_lcmBlock_eq {p j m n k : Nat} (hp : IsPrime p) (hj : 1 ≤ j)
    (hge : k ≤ p ^ j) (hlcm : lcmBlock m k = lcmBlock n k) :
    multCount m k (p ^ j) = multCount n k (p ^ j) := by
  have hpos : 0 < p ^ j := Nat.pow_pos hp.pos
  have hm1 := multCount_le_one_of_ge (n := m) hpos hge
  have hn1 := multCount_le_one_of_ge (n := n) hpos hge
  have hiff : 0 < multCount m k (p ^ j) ↔ 0 < multCount n k (p ^ j) := by
    rw [multCount_pos_iff_exists_dvd hpos, multCount_pos_iff_exists_dvd hpos]
    rw [← pow_dvd_lcmBlock_iff hp hj, ← pow_dvd_lcmBlock_iff hp hj, hlcm]
  omega

/-- Universal Valuation-Spectrum Inequality (Prompt 191 baseline, proved from scratch in Init):
    If `lcmBlock m k = lcmBlock n k` and `n ≤ m`, then for every prime `p`,
    `padicVal p (prodBlock m k) ≤ padicVal p (prodBlock n k) + (e_p - max(v_p(m - n), v_p(k)))`. -/
theorem universal_valuation_spectrum {p m n k : Nat} (hp : IsPrime p) (hk : 1 ≤ k)
    (hnm : n ≤ m) (hlcm : lcmBlock m k = lcmBlock n k) :
    padicVal p (prodBlock m k) ≤
      padicVal p (prodBlock n k) +
        (padicVal p (L0 (k - 1)) - max (padicVal p (m - n)) (padicVal p k)) := by
  let B := max (padicVal p (lcmBlock m k)) (padicVal p (L0 (k - 1)))
  have hBm : padicVal p (lcmBlock m k) ≤ B := Nat.le_max_left _ _
  have hBn : padicVal p (lcmBlock n k) ≤ B := by rw [← hlcm]; exact hBm
  rw [padicVal_prodBlock_eq_sum_multCount hp hBm, padicVal_prodBlock_eq_sum_multCount hp hBn]
  let e := padicVal p (L0 (k - 1))
  let t := max (padicVal p (m - n)) (padicVal p k)
  have hterm : ∀ j, j < B →
      multCount m k (p ^ (j + 1)) ≤
        multCount n k (p ^ (j + 1)) + (if t ≤ j ∧ j < e then 1 else 0) := by
    intro j _
    have hpos : 0 < p ^ (j + 1) := Nat.pow_pos hp.pos
    by_cases h1 : j + 1 ≤ padicVal p k
    · have hdk : p ^ (j + 1) ∣ k := (pow_dvd_iff_le_padicVal hp.two_le hk).mpr h1
      rw [multCount_eq_of_dvd_k hpos hdk, multCount_eq_of_dvd_k hpos hdk]
      omega
    · by_cases h2 : j + 1 ≤ padicVal p (m - n)
      · have hdd : p ^ (j + 1) ∣ (m - n) := by
          by_cases hmn : m - n = 0
          · rw [hmn]; exact Nat.dvd_zero _
          · exact (pow_dvd_iff_le_padicVal hp.two_le (Nat.pos_of_ne_zero hmn)).mpr h2
        rw [multCount_eq_of_dvd_diff hpos hnm hdd]
        omega
      · by_cases h3 : e < j + 1
        · have hge : k ≤ p ^ (j + 1) := by
            have hnotlt : ¬ (p ^ (j + 1) < k) := by
              rw [pow_succ_lt_iff_le_padicVal_L0 hp hk]; omega
            omega
          rw [multCount_eq_of_lcmBlock_eq hp (by omega) hge hlcm]
          omega
        · have hcond : t ≤ j ∧ j < e := by omega
          simp only [hcond, ↓reduceIte]
          exact multCount_diff_le_one m n k (p ^ (j + 1)) hpos
  have hsum_le := sumRange_le_sumRange B hterm
  rw [sumRange_add] at hsum_le
  have hind : ∀ N, sumRange (fun j => if t ≤ j ∧ j < e then 1 else 0) N = min N e - t := by
    intro N
    induction N with
    | zero => simp [sumRange]
    | succ N ih =>
      simp only [sumRange, ih]
      split
      · next h => omega
      · next h => omega
  rw [hind B] at hsum_le
  have hmin : min B e = e := Nat.min_eq_right (Nat.le_max_right _ _)
  rw [hmin] at hsum_le
  exact hsum_le

theorem universal_valuation_spectrum_symm {p m n k : Nat} (hp : IsPrime p) (hk : 1 ≤ k)
    (hnm : n ≤ m) (hlcm : lcmBlock m k = lcmBlock n k) :
    padicVal p (prodBlock n k) ≤
      padicVal p (prodBlock m k) +
        (padicVal p (L0 (k - 1)) - max (padicVal p (m - n)) (padicVal p k)) := by
  let B := max (padicVal p (lcmBlock m k)) (padicVal p (L0 (k - 1)))
  have hBm : padicVal p (lcmBlock m k) ≤ B := Nat.le_max_left _ _
  have hBn : padicVal p (lcmBlock n k) ≤ B := by rw [← hlcm]; exact hBm
  rw [padicVal_prodBlock_eq_sum_multCount hp hBm, padicVal_prodBlock_eq_sum_multCount hp hBn]
  let e := padicVal p (L0 (k - 1))
  let t := max (padicVal p (m - n)) (padicVal p k)
  have hterm : ∀ j, j < B →
      multCount n k (p ^ (j + 1)) ≤
        multCount m k (p ^ (j + 1)) + (if t ≤ j ∧ j < e then 1 else 0) := by
    intro j _
    have hpos : 0 < p ^ (j + 1) := Nat.pow_pos hp.pos
    by_cases h1 : j + 1 ≤ padicVal p k
    · have hdk : p ^ (j + 1) ∣ k := (pow_dvd_iff_le_padicVal hp.two_le hk).mpr h1
      rw [multCount_eq_of_dvd_k hpos hdk, multCount_eq_of_dvd_k hpos hdk]
      omega
    · by_cases h2 : j + 1 ≤ padicVal p (m - n)
      · have hdd : p ^ (j + 1) ∣ (m - n) := by
          by_cases hmn : m - n = 0
          · rw [hmn]; exact Nat.dvd_zero _
          · exact (pow_dvd_iff_le_padicVal hp.two_le (Nat.pos_of_ne_zero hmn)).mpr h2
        rw [multCount_eq_of_dvd_diff hpos hnm hdd]
        omega
      · by_cases h3 : e < j + 1
        · have hge : k ≤ p ^ (j + 1) := by
            have hnotlt : ¬ (p ^ (j + 1) < k) := by
              rw [pow_succ_lt_iff_le_padicVal_L0 hp hk]; omega
            omega
          rw [multCount_eq_of_lcmBlock_eq hp (by omega) hge hlcm]
          omega
        · have hcond : t ≤ j ∧ j < e := by omega
          simp only [hcond, ↓reduceIte]
          exact multCount_diff_le_one n m k (p ^ (j + 1)) hpos
  have hsum_le := sumRange_le_sumRange B hterm
  rw [sumRange_add] at hsum_le
  have hind : ∀ N, sumRange (fun j => if t ≤ j ∧ j < e then 1 else 0) N = min N e - t := by
    intro N
    induction N with
    | zero => simp [sumRange]
    | succ N ih =>
      simp only [sumRange, ih]
      split
      · next h => omega
      · next h => omega
  rw [hind B] at hsum_le
  have hmin : min B e = e := Nat.min_eq_right (Nat.le_max_right _ _)
  rw [hmin] at hsum_le
  exact hsum_le

/-! ## Section 3: The CRT Modulus `MStar` and Part 1 — Nearly-CRT Shifts -/

/-- Decidable check that `q` is a prime power `p^j` with `p` prime and `j ≥ 1`. -/
def isPrimePower (q : Nat) : Prop :=
  ∃ p j, IsPrime p ∧ 1 ≤ j ∧ q = p ^ j

set_option linter.unusedVariables false in
private def stripFactor (n p : Nat) : Nat :=
  if h : 2 ≤ p ∧ 0 < n ∧ p ∣ n then
    stripFactor (n / p) p
  else
    n
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2.1 (Nat.lt_of_lt_of_le (by decide) h.1)

private theorem stripFactor_eq_one_iff {n p : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    stripFactor n p = 1 ↔ ∃ j, n = p ^ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    conv => lhs; unfold stripFactor
    by_cases hd : p ∣ n
    · simp only [hp, hn, hd, and_self, ↓reduceDIte]
      have hdiv_pos : 0 < n / p := div_pos_of_le (by omega) (Nat.le_of_dvd hn hd)
      have hdiv_lt : n / p < n := Nat.div_lt_self hn (by omega)
      rw [ih (n / p) hdiv_lt hdiv_pos]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j + 1, ?_⟩
        rw [Nat.pow_succ, ← hj, Nat.div_mul_cancel hd]
      · rintro ⟨j, hj⟩
        cases j with
        | zero =>
          simp [Nat.pow_zero] at hj
          subst hj
          have := Nat.le_of_dvd (by decide) hd
          omega
        | succ j' =>
          refine ⟨j', ?_⟩
          rw [hj, Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
    · simp only [hp, hn, hd, and_false, ↓reduceDIte]
      constructor
      · intro h1; exact ⟨0, by simp [h1]⟩
      · rintro ⟨j, hj⟩
        cases j with
        | zero => simpa [Nat.pow_zero] using hj
        | succ j' =>
          exfalso
          apply hd
          rw [hj, Nat.pow_succ]
          exact Nat.dvd_mul_left p _

private def isPrimePowerBool (q : Nat) : Bool :=
  if h : 2 ≤ q then
    let p := (findSmallestPrimeDiv q 2 h (Nat.le_refl 2) (fun _ h1 h2 => by omega)).1
    stripFactor q p == 1
  else
    false

private theorem isPrimePowerBool_eq_true_iff (q : Nat) :
    isPrimePowerBool q = true ↔ isPrimePower q := by
  unfold isPrimePowerBool
  split
  · next h2 =>
    let res := findSmallestPrimeDiv q 2 h2 (Nat.le_refl 2) (fun _ h1 h2' => by omega)
    have hp : IsPrime res.1 := res.2.1
    have hdiv : res.1 ∣ q := res.2.2
    simp only [beq_iff_eq]
    rw [stripFactor_eq_one_iff hp.two_le (by omega)]
    constructor
    · rintro ⟨j, hj⟩
      cases j with
      | zero => simp at hj; omega
      | succ j' => exact ⟨res.1, j' + 1, hp, by omega, hj⟩
    · rintro ⟨r, j, hr, hj, hq⟩
      have hpr : res.1 = r := by
        have hd1 : res.1 ∣ r ^ j := hq ▸ hdiv
        have hd2 : res.1 ∣ r := hp.dvd_pow hd1
        rcases hr.2 res.1 hd2 with h1 | h2'
        · exact absurd h1 hp.ne_one
        · exact h2'
      subst hpr
      exact ⟨j, hq⟩
  · next hnot =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨p, j, hp, hj, hq⟩
    have hge : 2 ≤ p ^ j := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (Nat.pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
    omega

/-- `MStarAux k m` = lcm of all prime powers `q < m` with `¬ (q ∣ k)`. -/
def MStarAux (k : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 =>
    if isPrimePowerBool m && !(k % m == 0) then
      Nat.lcm (MStarAux k m) m
    else
      MStarAux k m

/-- `MStar k` = $M_k^* := \operatorname{lcm}\{q < k : q \text{ prime power}, q \nmid k\}$. -/
def MStar (k : Nat) : Nat := MStarAux k k

theorem MStarAux_pos (k m : Nat) : 0 < MStarAux k m := by
  induction m with
  | zero => simp [MStarAux]
  | succ m ih =>
    unfold MStarAux
    split
    · next h =>
      have hpp : isPrimePowerBool m = true := (Bool.and_eq_true _ _).mp h |>.1
      rcases (isPrimePowerBool_eq_true_iff m).mp hpp with ⟨p, j, hp, _, hm⟩
      have hm_pos : 0 < m := by rw [hm]; exact Nat.pow_pos hp.pos
      exact lcm_pos ih hm_pos
    · exact ih

theorem MStar_pos (k : Nat) : 0 < MStar k := MStarAux_pos k k

theorem pow_dvd_MStarAux_iff {p j k m : Nat} (hp : IsPrime p) (hj : 1 ≤ j) :
    p ^ j ∣ MStarAux k m ↔ ∃ q, q < m ∧ isPrimePower q ∧ ¬ (q ∣ k) ∧ p ^ j ∣ q := by
  induction m with
  | zero =>
    constructor
    · intro hd
      have hle : p ^ j ≤ 1 := Nat.le_of_dvd (by decide) hd
      have hge : 2 ≤ p ^ j := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (Nat.pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
      omega
    · rintro ⟨q, hq, _⟩; omega
  | succ m ih =>
    unfold MStarAux
    by_cases hcond : (isPrimePowerBool m && !(k % m == 0)) = true
    · simp only [hcond, ↓reduceIte]
      have hpp_b : isPrimePowerBool m = true := (Bool.and_eq_true _ _).mp hcond |>.1
      have hnd_b : (!(k % m == 0)) = true := (Bool.and_eq_true _ _).mp hcond |>.2
      have hpp : isPrimePower m := (isPrimePowerBool_eq_true_iff m).mp hpp_b
      have hnd : ¬ (m ∣ k) := by
        intro hd
        have hmod : k % m = 0 := Nat.mod_eq_zero_of_dvd hd
        simp [hmod] at hnd_b
      have hm_pos : 0 < m := by
        rcases hpp with ⟨r, t, hr, _, hm⟩; rw [hm]; exact Nat.pow_pos hr.pos
      rw [pow_dvd_lcm_iff hp (MStarAux_pos k m) hm_pos, ih]
      constructor
      · rintro (⟨q, hqm, hqpp, hqnd, hqp⟩ | hpm)
        · exact ⟨q, by omega, hqpp, hqnd, hqp⟩
        · exact ⟨m, Nat.lt_succ_self m, hpp, hnd, hpm⟩
      · rintro ⟨q, hqm, hqpp, hqnd, hqp⟩
        by_cases heq : q = m
        · subst heq; exact Or.inr hqp
        · exact Or.inl ⟨q, by omega, hqpp, hqnd, hqp⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨q, hqm, hqpp, hqnd, hqp⟩
        exact ⟨q, by omega, hqpp, hqnd, hqp⟩
      · rintro ⟨q, hqm, hqpp, hqnd, hqp⟩
        by_cases heq : q = m
        · subst heq
          exfalso
          apply hcond
          have hpp_b : isPrimePowerBool q = true := (isPrimePowerBool_eq_true_iff q).mpr hqpp
          have hmod_ne : k % q ≠ 0 := fun hz => hqnd (Nat.dvd_of_mod_eq_zero hz)
          simp [hpp_b, hmod_ne]
        · exact ⟨q, by omega, hqpp, hqnd, hqp⟩

theorem padicVal_MStar {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) :
    padicVal p (MStar k) =
      if padicVal p k < padicVal p (L0 (k - 1)) then padicVal p (L0 (k - 1)) else 0 := by
  let e := padicVal p (L0 (k - 1))
  have hchar : ∀ j, 1 ≤ j →
      (p ^ j ∣ MStar k ↔ j ≤ e ∧ padicVal p k < e) := by
    intro j hj
    unfold MStar
    rw [pow_dvd_MStarAux_iff hp hj]
    constructor
    · rintro ⟨q, hqk, ⟨r, t, hr, ht, hq⟩, hqnd, hqp⟩
      subst hq
      have hpr : p = r := by
        have h1 : p ∣ p ^ j := by
          cases j with
          | zero => omega
          | succ j' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _
        have h2 : p ∣ r := hp.dvd_pow (Nat.dvd_trans h1 hqp)
        rcases hr.2 p h2 with h3 | h4
        · exact absurd h3 hp.ne_one
        · exact h4
      subst hpr
      have hjt : j ≤ t := by
        have := (pow_dvd_iff_le_padicVal hp.two_le (Nat.pow_pos hp.pos)).mp hqp
        rw [padicVal_pow hp.two_le] at this
        exact this
      have hte : t ≤ e := by
        cases t with
        | zero => omega
        | succ t' => exact (pow_succ_lt_iff_le_padicVal_L0 hp hk).mp hqk
      have hvk : padicVal p k < t := by
        by_cases hle : t ≤ padicVal p k
        · exact absurd ((pow_dvd_iff_le_padicVal hp.two_le hk).mpr hle) hqnd
        · omega
      exact ⟨by omega, by omega⟩
    · rintro ⟨hje, hvk⟩
      have he_pos : 1 ≤ e := by omega
      have hpe_lt : p ^ e < k := by
        cases heq : e with
        | zero => omega
        | succ e' =>
          have : e' + 1 ≤ padicVal p (L0 (k - 1)) := by omega
          exact (pow_succ_lt_iff_le_padicVal_L0 hp hk).mpr this
      have hpe_nd : ¬ (p ^ e ∣ k) := by
        rw [pow_dvd_iff_le_padicVal hp.two_le hk]; omega
      exact ⟨p ^ e, hpe_lt, ⟨p, e, hp, he_pos, rfl⟩, hpe_nd, Nat.pow_dvd_pow p hje⟩
  split
  · next hlt =>
    apply Nat.le_antisymm
    · by_cases hv0 : padicVal p (MStar k) = 0
      · omega
      · have hd := pow_padicVal_dvd hp.two_le (MStar_pos k)
        exact ((hchar _ (by omega)).mp hd).1
    · by_cases he0 : e = 0
      · omega
      · rw [← pow_dvd_iff_le_padicVal hp.two_le (MStar_pos k)]
        exact (hchar e (by omega)).mpr ⟨Nat.le_refl e, hlt⟩
  · next hge =>
    by_cases hv0 : padicVal p (MStar k) = 0
    · exact hv0
    · exfalso
      have hd := pow_padicVal_dvd hp.two_le (MStar_pos k)
      have hlt := ((hchar _ (by omega)).mp hd).2
      exact hge hlt

/-- `L0 (k - 1) ∣ k * MStar k` for every `k ≥ 1`. -/
theorem L0_dvd_k_mul_MStar {k : Nat} (hk : 1 ≤ k) :
    L0 (k - 1) ∣ k * MStar k := by
  rw [dvd_iff_forall_prime_padicVal_le (L0_pos (k - 1)) (Nat.mul_pos hk (MStar_pos k))]
  intro p hp
  rw [padicVal_mul hp hk (MStar_pos k), padicVal_MStar hp hk]
  split <;> omega

/-- Part 1 Core Theorem A: `nearly_crt_shift_divisibility`
    If `L_k(m) = L_k(n)` and `M_k^* ∣ Q * (m - n)` with `Q ≥ 1`, then
    `P_k(m) ∣ Q * P_k(n)` AND `P_k(n) ∣ Q * P_k(m)`. -/
theorem nearly_crt_shift_divisibility {m n k Q : Nat} (hk : 1 ≤ k) (hnm : n < m)
    (hQ : 1 ≤ Q) (hdiv : MStar k ∣ Q * (m - n)) (hlcm : lcmBlock m k = lcmBlock n k) :
    prodBlock m k ∣ Q * prodBlock n k ∧ prodBlock n k ∣ Q * prodBlock m k := by
  have hD : 0 < m - n := by omega
  have hQD : 0 < Q * (m - n) := Nat.mul_pos hQ hD
  have hspec_bound : ∀ p, IsPrime p →
      padicVal p (L0 (k - 1)) - max (padicVal p (m - n)) (padicVal p k) ≤ padicVal p Q := by
    intro p hp
    have hv_mstar : padicVal p (MStar k) ≤ padicVal p Q + padicVal p (m - n) := by
      rw [← padicVal_mul hp hQ hD]
      exact padicVal_le_of_dvd hp.two_le hQD hdiv
    rw [padicVal_MStar hp hk] at hv_mstar
    split at hv_mstar <;> omega
  constructor
  · rw [dvd_iff_forall_prime_padicVal_le (prodBlock_pos m k) (Nat.mul_pos hQ (prodBlock_pos n k))]
    intro p hp
    rw [padicVal_mul hp hQ (prodBlock_pos n k)]
    have h1 := universal_valuation_spectrum hp hk (Nat.le_of_lt hnm) hlcm
    have h2 := hspec_bound p hp
    omega
  · rw [dvd_iff_forall_prime_padicVal_le (prodBlock_pos n k) (Nat.mul_pos hQ (prodBlock_pos m k))]
    intro p hp
    rw [padicVal_mul hp hQ (prodBlock_pos m k)]
    have h1 := universal_valuation_spectrum_symm hp hk (Nat.le_of_lt hnm) hlcm
    have h2 := hspec_bound p hp
    omega

/-- Corollary (Prompt 190 CRT Adversary Kill recovered as `Q = 1`):
    Whenever `M_k^* ∣ (m - n)` and `n < m`, `L_k(m) ≠ L_k(n)` unconditionally! -/
theorem crt_adversary_kill_from_Q1 {m n k : Nat} (hk : 1 ≤ k) (hnm : n < m)
    (hdiv : MStar k ∣ (m - n)) : lcmBlock m k ≠ lcmBlock n k := by
  intro hlcm
  have hdiv1 : MStar k ∣ 1 * (m - n) := by simpa using hdiv
  have h1 := (nearly_crt_shift_divisibility hk hnm (Nat.le_refl 1) hdiv1 hlcm).1
  simp only [Nat.one_mul] at h1
  have hle : prodBlock m k ≤ prodBlock n k := Nat.le_of_dvd (prodBlock_pos n k) h1
  have hlt : prodBlock n k < prodBlock m k := prodBlock_lt_of_lt hk hnm
  omega

/-- Product-block ratio inequality: `(m + k)^k * P_k(n) ≤ (n + k)^k * P_k(m)` for `n ≤ m`. -/
theorem pow_mul_prodBlock_le {m n k : Nat} (hnm : n ≤ m) :
    (m + k) ^ k * prodBlock n k ≤ (n + k) ^ k * prodBlock m k := by
  suffices hgen : ∀ c, k ≤ c → (m + c) ^ k * prodBlock n k ≤ (n + c) ^ k * prodBlock m k from
    hgen k (Nat.le_refl k)
  induction k with
  | zero => intro c _; simp [prodBlock, Nat.pow_zero]
  | succ k ih =>
    intro c hc
    have hprev := ih c (by omega)
    have hstep : (m + c) * (n + k + 1) ≤ (n + c) * (m + k + 1) := by
      have hm : m = n + (m - n) := by omega
      have h1 : (m + c) * (n + (k + 1)) = m * n + m * (k + 1) + c * n + c * (k + 1) := by
        rw [Nat.add_mul, Nat.mul_add m, Nat.mul_add c]; omega
      have h2 : (n + c) * (m + (k + 1)) = n * m + n * (k + 1) + c * m + c * (k + 1) := by
        rw [Nat.add_mul, Nat.mul_add n, Nat.mul_add c]; omega
      have h3 : (m - n) * (k + 1) ≤ (m - n) * c := Nat.mul_le_mul_left (m - n) hc
      have h4 : m * (k + 1) + c * n ≤ n * (k + 1) + c * m := by
        have hma : m * (k + 1) = n * (k + 1) + (m - n) * (k + 1) := by
          conv => lhs; rw [hm]
          exact Nat.add_mul n (m - n) (k + 1)
        have hcm : c * m = c * n + c * (m - n) := by
          conv => lhs; rw [hm]
          exact Nat.mul_add c n (m - n)
        rw [hma, hcm, Nat.mul_comm c (m - n)]
        omega
      have hrew1 : n + k + 1 = n + (k + 1) := by omega
      have hrew2 : m + k + 1 = m + (k + 1) := by omega
      rw [hrew1, hrew2, h1, h2, Nat.mul_comm n m]
      omega
    unfold prodBlock
    rw [Nat.pow_succ, Nat.pow_succ]
    calc (m + c) ^ k * (m + c) * (prodBlock n k * (n + k + 1))
        = ((m + c) ^ k * prodBlock n k) * ((m + c) * (n + k + 1)) := by ac_rfl
      _ ≤ ((n + c) ^ k * prodBlock m k) * ((n + c) * (m + k + 1)) :=
          Nat.mul_le_mul hprev hstep
      _ = (n + c) ^ k * (n + c) * (prodBlock m k * (m + k + 1)) := by ac_rfl

/-- Upper product-block ratio inequality: `(n + 1)^k * P_k(m) ≤ (m + 1)^k * P_k(n)` for `n ≤ m`. -/
theorem pow_one_mul_prodBlock_le {m n k : Nat} (hnm : n ≤ m) :
    (n + 1) ^ k * prodBlock m k ≤ (m + 1) ^ k * prodBlock n k := by
  induction k with
  | zero => simp [prodBlock, Nat.pow_zero]
  | succ k ih =>
    have hstep : (n + 1) * (m + k + 1) ≤ (m + 1) * (n + k + 1) := by
      have h1 : (n + 1) * (m + k + 1) = n * m + n * k + n + m + k + 1 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have h2 : (m + 1) * (n + k + 1) = m * n + m * k + m + n + k + 1 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have hnk : n * k ≤ m * k := Nat.mul_le_mul_right k hnm
      rw [h1, h2, Nat.mul_comm m n]
      omega
    unfold prodBlock
    rw [Nat.pow_succ, Nat.pow_succ]
    calc (n + 1) ^ k * (n + 1) * (prodBlock m k * (m + k + 1))
        = ((n + 1) ^ k * prodBlock m k) * ((n + 1) * (m + k + 1)) := by ac_rfl
      _ ≤ ((m + 1) ^ k * prodBlock n k) * ((m + 1) * (n + k + 1)) :=
          Nat.mul_le_mul ih hstep
      _ = (m + 1) ^ k * (m + 1) * (prodBlock n k * (n + k + 1)) := by ac_rfl

/-- Part 1 Core Theorem B: `nearly_crt_shift_ratio_bound`
    If `M_k^* ∣ Q * (m - n)` and `L_k(m) = L_k(n)` with `n < m`, then
    `(m + k)^k ≤ Q * (n + k)^k`. -/
theorem nearly_crt_shift_ratio_bound {m n k Q : Nat} (hk : 1 ≤ k) (hnm : n < m)
    (hQ : 1 ≤ Q) (hdiv : MStar k ∣ Q * (m - n)) (hlcm : lcmBlock m k = lcmBlock n k) :
    (m + k) ^ k ≤ Q * (n + k) ^ k := by
  have hdvd := (nearly_crt_shift_divisibility hk hnm hQ hdiv hlcm).1
  have hP_le : prodBlock m k ≤ Q * prodBlock n k :=
    Nat.le_of_dvd (Nat.mul_pos hQ (prodBlock_pos n k)) hdvd
  have h1 : (m + k) ^ k * prodBlock n k ≤ Q * (n + k) ^ k * prodBlock n k := by
    calc (m + k) ^ k * prodBlock n k
        ≤ (n + k) ^ k * prodBlock m k := pow_mul_prodBlock_le (Nat.le_of_lt hnm)
      _ ≤ (n + k) ^ k * (Q * prodBlock n k) := Nat.mul_le_mul_left _ hP_le
      _ = Q * (n + k) ^ k * prodBlock n k := by ac_rfl
  exact le_of_mul_le_mul_right_nat h1 (prodBlock_pos n k)

/-- Binomial coefficients for pure-integer binomial bounds and Nair's theorem. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt : ∀ m r, m < r → choose m r = 0 := by
  intro m
  induction m with
  | zero => intro r hr; cases r with | zero => omega | succ r' => rfl
  | succ m ihm =>
    intro r hr
    cases r with
    | zero => omega
    | succ r' =>
      unfold choose
      rw [ihm r' (by omega), ihm (r' + 1) (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold choose
    rw [ih, choose_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, ih]; omega

/-- Elementary binomial term lower bound: `choose k r * a^(k - r) * b^r ≤ (a + b)^k` for `r ≤ k`. -/
theorem choose_mul_pow_le_add_pow (a b : Nat) :
    ∀ k r, r ≤ k → choose k r * a ^ (k - r) * b ^ r ≤ (a + b) ^ k := by
  intro k
  induction k with
  | zero =>
    intro r hr
    have : r = 0 := by omega
    subst this
    simp [choose, Nat.pow_zero]
  | succ k ih =>
    intro r hr
    cases r with
    | zero =>
      simp only [choose, Nat.sub_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
      exact Nat.pow_le_pow_left (Nat.le_add_right a b) (k + 1)
    | succ r' =>
      by_cases heq : r' = k
      · subst heq
        simp only [choose_self, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
        exact Nat.pow_le_pow_left (Nat.le_add_left b a) (r' + 1)
      · have hr' : r' ≤ k := by omega
        have hr'1 : r' + 1 ≤ k := by omega
        have h1 := ih r' hr'
        have h2 := ih (r' + 1) hr'1
        have hsub : k + 1 - (r' + 1) = k - r' := by omega
        have hsub2 : k - r' = (k - (r' + 1)) + 1 := by omega
        rw [hsub]
        unfold choose
        rw [Nat.add_mul, Nat.add_mul]
        have term1 : choose k r' * a ^ (k - r') * b ^ (r' + 1) ≤ (a + b) ^ k * b := by
          rw [Nat.pow_succ, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right b h1
        have term2 : choose k (r' + 1) * a ^ (k - r') * b ^ (r' + 1) ≤ (a + b) ^ k * a := by
          have hrew : choose k (r' + 1) * a ^ (k - r') * b ^ (r' + 1) =
              (choose k (r' + 1) * a ^ (k - (r' + 1)) * b ^ (r' + 1)) * a := by
            rw [hsub2, Nat.pow_succ]; ac_rfl
          rw [hrew]
          exact Nat.mul_le_mul_right a h2
        calc choose k r' * a ^ (k - r') * b ^ (r' + 1) +
                choose k (r' + 1) * a ^ (k - r') * b ^ (r' + 1)
            ≤ (a + b) ^ k * b + (a + b) ^ k * a := Nat.add_le_add term1 term2
          _ = (a + b) ^ k * (a + b) := by rw [Nat.mul_add, Nat.add_comm]
          _ = (a + b) ^ (k + 1) := (Nat.pow_succ _ _).symm

/-- First-order Bernoulli lower bound: `a^k + k * a^(k-1) * b ≤ (a + b)^k` for `1 ≤ k`. -/
theorem bernoulli_add_pow (a b : Nat) :
    ∀ k, 1 ≤ k → a ^ k + k * a ^ (k - 1) * b ≤ (a + b) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [Nat.pow_one]
    | succ k' =>
      have hprev := ih (by omega)
      have h1 : (a ^ (k' + 1) + (k' + 1) * a ^ k' * b) * (a + b) ≤ (a + b) ^ (k' + 1) * (a + b) :=
        Nat.mul_le_mul_right (a + b) hprev
      have h2 : a ^ (k' + 2) + (k' + 2) * a ^ (k' + 1) * b ≤
          (a ^ (k' + 1) + (k' + 1) * a ^ k' * b) * (a + b) := by
        have hexp : (a ^ (k' + 1) + (k' + 1) * a ^ k' * b) * (a + b) =
            a ^ (k' + 1) * a + a ^ (k' + 1) * b + (k' + 1) * (a ^ k' * a) * b +
              (k' + 1) * a ^ k' * b * b := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have : (k' + 1) * a ^ k' * b * a = (k' + 1) * (a ^ k' * a) * b := by ac_rfl
          omega
        rw [hexp]
        have hp1 : a ^ (k' + 2) = a ^ (k' + 1) * a := Nat.pow_succ a (k' + 1)
        have hp2 : a ^ (k' + 1) = a ^ k' * a := Nat.pow_succ a k'
        rw [hp1, ← hp2]
        have hlin : (k' + 2) * a ^ (k' + 1) * b =
            a ^ (k' + 1) * b + (k' + 1) * a ^ (k' + 1) * b := by
          have : (k' + 2) * a ^ (k' + 1) = a ^ (k' + 1) + (k' + 1) * a ^ (k' + 1) := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
          rw [this, Nat.add_mul]
        rw [hlin]
        omega
      rw [Nat.pow_succ]
      exact Nat.le_trans h2 h1

/-- General `r`-th binomial bound for `Q`-deficient CRT shifts:
    `choose k r * (m - n)^r ≤ Q * (n + k)^r` for all `r ≤ k`. -/
theorem nearly_crt_binomial_bound {m n k Q r : Nat} (hk : 1 ≤ k) (hnm : n < m)
    (hQ : 1 ≤ Q) (hr : r ≤ k) (hdiv : MStar k ∣ Q * (m - n))
    (hlcm : lcmBlock m k = lcmBlock n k) :
    choose k r * (m - n) ^ r ≤ Q * (n + k) ^ r := by
  have hrat := nearly_crt_shift_ratio_bound hk hnm hQ hdiv hlcm
  have hmk : m + k = (n + k) + (m - n) := by omega
  rw [hmk] at hrat
  have hbin := choose_mul_pow_le_add_pow (n + k) (m - n) k r hr
  have hcomb : choose k r * (n + k) ^ (k - r) * (m - n) ^ r ≤ Q * (n + k) ^ k :=
    Nat.le_trans hbin hrat
  have hpow : (n + k) ^ k = (n + k) ^ (k - r) * (n + k) ^ r := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hr]
  rw [hpow] at hcomb
  have hrearr : (choose k r * (m - n) ^ r) * (n + k) ^ (k - r) ≤
      (Q * (n + k) ^ r) * (n + k) ^ (k - r) := by
    calc (choose k r * (m - n) ^ r) * (n + k) ^ (k - r)
        = choose k r * (n + k) ^ (k - r) * (m - n) ^ r := by ac_rfl
      _ ≤ Q * ((n + k) ^ (k - r) * (n + k) ^ r) := hcomb
      _ = (Q * (n + k) ^ r) * (n + k) ^ (k - r) := by ac_rfl
  exact le_of_mul_le_mul_right_nat hrearr (Nat.pow_pos (by omega))

/-- First-order linear lower bound on `n + k` for `Q`-deficient CRT shifts:
    `k * (m - n) ≤ (Q - 1) * (n + k)`. -/
theorem nearly_crt_linear_bound {m n k Q : Nat} (hk : 1 ≤ k) (hnm : n < m)
    (hQ : 1 ≤ Q) (hdiv : MStar k ∣ Q * (m - n)) (hlcm : lcmBlock m k = lcmBlock n k) :
    k * (m - n) ≤ (Q - 1) * (n + k) := by
  have hrat := nearly_crt_shift_ratio_bound hk hnm hQ hdiv hlcm
  have hmk : m + k = (n + k) + (m - n) := by omega
  rw [hmk] at hrat
  have hbern := bernoulli_add_pow (n + k) (m - n) k hk
  have hcomb : (n + k) ^ k + k * (n + k) ^ (k - 1) * (m - n) ≤ Q * (n + k) ^ k :=
    Nat.le_trans hbern hrat
  have hQsub : Q * (n + k) ^ k = (n + k) ^ k + (Q - 1) * (n + k) ^ k := by
    have : Q = 1 + (Q - 1) := by omega
    conv => lhs; rw [this]
    rw [Nat.add_mul, Nat.one_mul]
  rw [hQsub] at hcomb
  have hcancel : k * (n + k) ^ (k - 1) * (m - n) ≤ (Q - 1) * (n + k) ^ k := by omega
  have hpow : (n + k) ^ k = (n + k) ^ (k - 1) * (n + k) := by
    rw [← Nat.pow_succ]; congr 1; omega
  rw [hpow] at hcancel
  have hrearr : (k * (m - n)) * (n + k) ^ (k - 1) ≤ ((Q - 1) * (n + k)) * (n + k) ^ (k - 1) := by
    calc (k * (m - n)) * (n + k) ^ (k - 1)
        = k * (n + k) ^ (k - 1) * (m - n) := by ac_rfl
      _ ≤ (Q - 1) * ((n + k) ^ (k - 1) * (n + k)) := hcancel
      _ = ((Q - 1) * (n + k)) * (n + k) ^ (k - 1) := by ac_rfl
  exact le_of_mul_le_mul_right_nat hrearr (Nat.pow_pos (by omega))

/-- Congruence `D ∣ (P_k(m) - P_k(n))` whenever `n ≤ m` and `D = m - n`. -/
theorem diff_dvd_prodBlock_sub {m n k : Nat} (hnm : n ≤ m) :
    (m - n) ∣ (prodBlock m k - prodBlock n k) := by
  induction k with
  | zero => simp [prodBlock, Nat.dvd_zero]
  | succ k ih =>
    unfold prodBlock
    have hP_le : prodBlock n k ≤ prodBlock m k := by
      by_cases heq : n = m
      · subst heq; exact Nat.le_refl _
      · cases k with
        | zero => simp [prodBlock]
        | succ k' => exact Nat.le_of_lt (prodBlock_lt_of_lt (by omega) (by omega))
    have hrew : prodBlock m k * (m + k + 1) - prodBlock n k * (n + k + 1) =
        (prodBlock m k - prodBlock n k) * (m + k + 1) + prodBlock n k * (m - n) := by
      have hm1 : prodBlock m k = prodBlock n k + (prodBlock m k - prodBlock n k) := by omega
      have hm2 : m + k + 1 = (n + k + 1) + (m - n) := by omega
      have htot : prodBlock m k * (m + k + 1) =
          prodBlock n k * (n + k + 1) +
            ((prodBlock m k - prodBlock n k) * (m + k + 1) + prodBlock n k * (m - n)) := by
        conv => lhs; rw [hm1]
        rw [Nat.add_mul]
        conv => lhs; arg 1; rw [hm2]
        rw [Nat.mul_add]
        omega
      rw [htot, Nat.add_sub_cancel_left]
    rw [hrew]
    exact Nat.dvd_add (Nat.dvd_trans ih (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_left _ _)

/-- Part 1 Core Theorem C: `single_prime_deficient_crt_equation`
    If `p` is prime, `M_k^* ∣ p * (m - n)`, `n < m`, and `L_k(m) = L_k(n)`, then:
    1. Exact integer equation `P_k(m) = p * P_k(n)`;
    2. Two-sided power bounds `(m + k)^k ≤ p * (n + k)^k` and `p * (n + 1)^k ≤ (m + 1)^k`;
    3. Modular divisibility `(m - n) ∣ (p - 1) * P_k(n)`. -/
theorem single_prime_deficient_crt_equation {m n k p : Nat} (hk : 1 ≤ k) (hnm : n < m)
    (hp : IsPrime p) (hdiv : MStar k ∣ p * (m - n)) (hlcm : lcmBlock m k = lcmBlock n k) :
    prodBlock m k = p * prodBlock n k ∧
    (m + k) ^ k ≤ p * (n + k) ^ k ∧
    p * (n + 1) ^ k ≤ (m + 1) ^ k ∧
    (m - n) ∣ (p - 1) * prodBlock n k := by
  have hdivs := nearly_crt_shift_divisibility hk hnm hp.pos hdiv hlcm
  have hval_ne : ∀ r, IsPrime r → r ≠ p → padicVal r (prodBlock m k) = padicVal r (prodBlock n k) := by
    intro r hr hne
    have h1 := padicVal_le_of_dvd hr.two_le (Nat.mul_pos hp.pos (prodBlock_pos n k)) hdivs.1
    have h2 := padicVal_le_of_dvd hr.two_le (Nat.mul_pos hp.pos (prodBlock_pos m k)) hdivs.2
    rw [padicVal_mul hr hp.pos (prodBlock_pos n k), padicVal_prime_ne hr hp hne, Nat.zero_add] at h1
    rw [padicVal_mul hr hp.pos (prodBlock_pos m k), padicVal_prime_ne hr hp hne, Nat.zero_add] at h2
    omega
  have hval_p_le : padicVal p (prodBlock m k) ≤ 1 + padicVal p (prodBlock n k) := by
    have h1 := padicVal_le_of_dvd hp.two_le (Nat.mul_pos hp.pos (prodBlock_pos n k)) hdivs.1
    rw [padicVal_mul hp hp.pos (prodBlock_pos n k), padicVal_self hp.two_le] at h1
    exact h1
  have hval_p_gt : padicVal p (prodBlock n k) < padicVal p (prodBlock m k) := by
    by_cases hle : padicVal p (prodBlock m k) ≤ padicVal p (prodBlock n k)
    · exfalso
      have hmn_dvd : prodBlock m k ∣ prodBlock n k := by
        rw [dvd_iff_forall_prime_padicVal_le (prodBlock_pos m k) (prodBlock_pos n k)]
        intro r hr
        by_cases heq : r = p
        · subst heq; exact hle
        · exact Nat.le_of_eq (hval_ne r hr heq)
      have hle_P := Nat.le_of_dvd (prodBlock_pos n k) hmn_dvd
      have hlt_P := prodBlock_lt_of_lt hk hnm
      omega
    · omega
  have hval_p_eq : padicVal p (prodBlock m k) = 1 + padicVal p (prodBlock n k) := by omega
  have hEq : prodBlock m k = p * prodBlock n k := by
    apply eq_of_forall_prime_padicVal_eq (prodBlock_pos m k) (Nat.mul_pos hp.pos (prodBlock_pos n k))
    intro r hr
    rw [padicVal_mul hr hp.pos (prodBlock_pos n k)]
    by_cases heq : r = p
    · subst heq; rw [padicVal_self hp.two_le]; exact hval_p_eq
    · rw [padicVal_prime_ne hr hp heq, Nat.zero_add]; exact hval_ne r hr heq
  have hUpper := nearly_crt_shift_ratio_bound hk hnm hp.pos hdiv hlcm
  have hLower : p * (n + 1) ^ k ≤ (m + 1) ^ k := by
    have h1 := pow_one_mul_prodBlock_le (k := k) (Nat.le_of_lt hnm)
    rw [hEq] at h1
    have h2 : (p * (n + 1) ^ k) * prodBlock n k ≤ (m + 1) ^ k * prodBlock n k := by
      calc (p * (n + 1) ^ k) * prodBlock n k
          = (n + 1) ^ k * (p * prodBlock n k) := by ac_rfl
        _ ≤ (m + 1) ^ k * prodBlock n k := h1
    exact le_of_mul_le_mul_right_nat h2 (prodBlock_pos n k)
  have hMod : (m - n) ∣ (p - 1) * prodBlock n k := by
    have hsub := diff_dvd_prodBlock_sub (k := k) (Nat.le_of_lt hnm)
    rw [hEq] at hsub
    have hrew : p * prodBlock n k - prodBlock n k = (p - 1) * prodBlock n k := by
      have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
      conv => lhs; rw [hp1]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
    rwa [hrew] at hsub
  exact ⟨hEq, hUpper, hLower, hMod⟩

/-! ## Section 4: Nair's Pure-Integer Exponential Bound & Intermediate-Corridor Kill -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => simp [fact]
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem choose_mul_fact (n : Nat) :
    ∀ k, k ≤ n → choose n k * fact k * fact (n - k) = fact n := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    simp [choose, fact]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp [choose, fact]
    | succ k' =>
      by_cases heq : k' = n
      · subst heq
        rw [choose_self (k' + 1), Nat.sub_self]
        simp [fact]
      · have h1 := ih k' (by omega)
        have h2 := ih (k' + 1) (by omega)
        have hsub1 : n + 1 - (k' + 1) = n - k' := by omega
        have hsub2 : n - k' = (n - (k' + 1)) + 1 := by omega
        rw [hsub1]
        unfold choose
        rw [Nat.add_mul, Nat.add_mul]
        have t1 : choose n k' * fact (k' + 1) * fact (n - k') = (k' + 1) * fact n := by
          rw [fact_succ k']
          calc choose n k' * ((k' + 1) * fact k') * fact (n - k')
              = (k' + 1) * (choose n k' * fact k' * fact (n - k')) := by ac_rfl
            _ = (k' + 1) * fact n := by rw [h1]
        have t2 : choose n (k' + 1) * fact (k' + 1) * fact (n - k') = (n - k') * fact n := by
          rw [hsub2, fact_succ (n - (k' + 1))]
          calc choose n (k' + 1) * fact (k' + 1) * ((n - (k' + 1) + 1) * fact (n - (k' + 1)))
              = (n - (k' + 1) + 1) * (choose n (k' + 1) * fact (k' + 1) * fact (n - (k' + 1))) := by ac_rfl
            _ = (n - (k' + 1) + 1) * fact n := by rw [h2]
        rw [t1, t2, ← Nat.add_mul]
        have hsum : (k' + 1) + (n - k') = n + 1 := by omega
        rw [hsum, fact_succ]

theorem choose_add_mul_fact (a b : Nat) :
    (a + b + 1) * choose (a + b) a * (fact a * fact b) = fact (a + b + 1) := by
  have h := choose_mul_fact (a + b) a (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  rw [fact_succ (a + b)]
  calc (a + b + 1) * choose (a + b) a * (fact a * fact b)
      = (a + b + 1) * (choose (a + b) a * fact a * fact b) := by ac_rfl
    _ = (a + b + 1) * fact (a + b) := by rw [h]

/-- Pure-integer Pascal-recurrence representation of Nair's integral `L * ∫_0^1 x^a (1 - x)^b dx`. -/
def nairIntSum (a : Nat) : Nat → Nat → Int
  | 0, L => ((L / (a + 1) : Nat) : Int)
  | b + 1, L => nairIntSum a b L - nairIntSum (a + 1) b L

theorem nairIntSum_identity (b : Nat) :
    ∀ a L, (∀ j, j ≤ b → (a + j + 1) ∣ L) →
      (fact (a + b + 1) : Int) * nairIntSum a b L =
        ((fact a * fact b * L : Nat) : Int) := by
  induction b with
  | zero =>
    intro a L hd
    simp only [nairIntSum, Nat.add_zero]
    have hdiv : (a + 1) ∣ L := hd 0 (Nat.le_refl 0)
    have hnat : fact (a + 1) * (L / (a + 1)) = fact a * fact 0 * L := by
      rw [fact_succ a]
      simp only [fact, Nat.mul_one]
      calc (a + 1) * fact a * (L / (a + 1))
          = fact a * ((a + 1) * (L / (a + 1))) := by ac_rfl
        _ = fact a * L := by rw [Nat.mul_div_cancel' hdiv]
    rw [← Int.natCast_mul, hnat]
  | succ b ih =>
    intro a L hd
    unfold nairIntSum
    have h1 := ih a L (fun j hj => hd j (by omega))
    have h2 := ih (a + 1) L (fun j hj => by
      have := hd (j + 1) (by omega)
      have hrew : a + (j + 1) + 1 = a + 1 + j + 1 := by omega
      rwa [hrew] at this)
    have hf1 : fact (a + (b + 1) + 1) = (a + b + 2) * fact (a + b + 1) := by
      have : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
      rw [this, fact_succ]
    have hf2 : a + (b + 1) + 1 = (a + 1) + b + 1 := by omega
    rw [Int.mul_sub]
    have term1 : (fact (a + (b + 1) + 1) : Int) * nairIntSum a b L =
        ((a + b + 2 : Nat) : Int) * ((fact a * fact b * L : Nat) : Int) := by
      rw [hf1, Int.natCast_mul, Int.mul_assoc, h1]
    have term2 : (fact (a + (b + 1) + 1) : Int) * nairIntSum (a + 1) b L =
        ((a + 1 : Nat) : Int) * ((fact a * fact b * L : Nat) : Int) := by
      rw [hf2, h2]
      have hfac : fact (a + 1) * fact b * L = (a + 1) * (fact a * fact b * L) := by
        rw [fact_succ a]; ac_rfl
      rw [hfac, Int.natCast_mul]
    rw [term1, term2, ← Int.sub_mul]
    have hsub : (((a + b + 2 : Nat) : Int) - ((a + 1 : Nat) : Int)) = ((b + 1 : Nat) : Int) := by omega
    rw [hsub, ← Int.natCast_mul]
    congr 1
    rw [fact_succ b]
    ac_rfl

/-- Nair's Pure-Integer Divisibility Theorem (100% elementary, zero calculus):
    `(a + b + 1) * choose (a + b) a ∣ L0 (a + b + 1)` for all `a, b : Nat`. -/
theorem nair_divisibility (a b : Nat) :
    (a + b + 1) * choose (a + b) a ∣ L0 (a + b + 1) := by
  have hd : ∀ j, j ≤ b → (a + j + 1) ∣ L0 (a + b + 1) := fun j hj =>
    dvd_L0 (by omega) (by omega)
  have hid := nairIntSum_identity b a (L0 (a + b + 1)) hd
  rw [← choose_add_mul_fact a b] at hid
  have hfab_pos : 0 < fact a * fact b := Nat.mul_pos (fact_pos a) (fact_pos b)
  have hmul_eq : ((fact a * fact b : Nat) : Int) *
      ((((a + b + 1) * choose (a + b) a : Nat) : Int) * nairIntSum a b (L0 (a + b + 1))) =
      ((fact a * fact b : Nat) : Int) * (L0 (a + b + 1) : Int) := by
    rw [← Int.mul_assoc, Int.mul_comm ((fact a * fact b : Nat) : Int), ← Int.natCast_mul, hid]
    rw [← Int.natCast_mul]
  have hcancel : (((a + b + 1) * choose (a + b) a : Nat) : Int) * nairIntSum a b (L0 (a + b + 1)) =
      (L0 (a + b + 1) : Int) := Int.eq_of_mul_eq_mul_left (by omega) hmul_eq
  have hnonneg : 0 ≤ nairIntSum a b (L0 (a + b + 1)) := by
    by_cases hlt : nairIntSum a b (L0 (a + b + 1)) < 0
    · exfalso
      have hc_pos : 0 < (a + b + 1) * choose (a + b) a := by
        have hcf := choose_add_mul_fact a b
        have hf := fact_pos (a + b + 1)
        by_cases hz : (a + b + 1) * choose (a + b) a = 0
        · rw [hz, Nat.zero_mul] at hcf; omega
        · exact Nat.pos_of_ne_zero hz
      have hneg : (((a + b + 1) * choose (a + b) a : Nat) : Int) * nairIntSum a b (L0 (a + b + 1)) < 0 :=
        Int.mul_neg_of_pos_of_neg (by omega) hlt
      have hLpos := L0_pos (a + b + 1)
      omega
    · omega
  refine ⟨(nairIntSum a b (L0 (a + b + 1))).toNat, ?_⟩
  have htoNat : ((nairIntSum a b (L0 (a + b + 1))).toNat : Int) = nairIntSum a b (L0 (a + b + 1)) :=
    Int.toNat_of_nonneg hnonneg
  rw [← htoNat, ← Int.natCast_mul] at hcancel
  exact (Int.ofNat.inj hcancel).symm

theorem sumRange_choose_eq_two_pow (n : Nat) :
    sumRange (fun j => choose n j) (n + 1) = 2 ^ n := by
  induction n with
  | zero => simp [sumRange, choose, Nat.pow_zero]
  | succ n ih =>
    have hshift : ∀ m, sumRange (fun j => choose (n + 1) j) (m + 1) =
        1 + sumRange (fun j => choose n j) m + sumRange (fun j => choose n (j + 1)) m := by
      intro m
      induction m with
      | zero => simp [sumRange, choose]
      | succ m ihm =>
        change sumRange (fun j => choose (n + 1) j) (m + 1) + choose (n + 1) (m + 1) =
          1 + (sumRange (fun j => choose n j) m + choose n m) +
            (sumRange (fun j => choose n (j + 1)) m + choose n (m + 1))
        rw [ihm, choose_succ_succ]
        omega
    rw [hshift (n + 1)]
    have hgt : choose n (n + 1) = 0 := choose_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)
    have hrec : ∀ m, 1 + sumRange (fun j => choose n (j + 1)) m =
        sumRange (fun j => choose n j) (m + 1) := by
      intro m
      induction m with
      | zero => simp [sumRange, choose]
      | succ m ihm =>
        change 1 + (sumRange (fun j => choose n (j + 1)) m + choose n (m + 1)) =
          sumRange (fun j => choose n j) (m + 1) + choose n (m + 1)
        omega
    have h1 := hrec (n + 1)
    change 1 + sumRange (fun j => choose n (j + 1)) (n + 1) =
      sumRange (fun j => choose n j) (n + 1) + choose n (n + 1) at h1
    rw [hgt, Nat.add_zero] at h1
    rw [Nat.pow_succ]
    omega

theorem choose_succ_mul (n k : Nat) (hk : k < n) :
    (k + 1) * choose n (k + 1) = (n - k) * choose n k := by
  have h1 := choose_mul_fact n k (by omega)
  have h2 := choose_mul_fact n (k + 1) (by omega)
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hA : (k + 1) * choose n (k + 1) * (fact k * fact (n - (k + 1))) = fact n := by
    calc (k + 1) * choose n (k + 1) * (fact k * fact (n - (k + 1)))
        = choose n (k + 1) * ((k + 1) * fact k) * fact (n - (k + 1)) := by ac_rfl
      _ = choose n (k + 1) * fact (k + 1) * fact (n - (k + 1)) := rfl
      _ = fact n := h2
  have hB : (n - k) * choose n k * (fact k * fact (n - (k + 1))) = fact n := by
    calc (n - k) * choose n k * (fact k * fact (n - (k + 1)))
        = choose n k * fact k * ((n - (k + 1) + 1) * fact (n - (k + 1))) := by rw [← hsub]; ac_rfl
      _ = choose n k * fact k * fact (n - k) := by rw [hsub]; rfl
      _ = fact n := h1
  have heq : (k + 1) * choose n (k + 1) * (fact k * fact (n - (k + 1))) =
      (n - k) * choose n k * (fact k * fact (n - (k + 1))) := hA.trans hB.symm
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos k) (fact_pos (n - (k + 1)))) heq

theorem choose_le_central (n : Nat) : ∀ j, j ≤ n → choose n j ≤ choose n (n / 2) := by
  intro j hj
  by_cases hle : j ≤ n / 2
  · suffices hup : ∀ d, ∀ i, i + d ≤ n / 2 → choose n i ≤ choose n (i + d) by
      have := hup (n / 2 - j) j (by omega)
      rwa [Nat.add_sub_of_le hle] at this
    intro d
    induction d with
    | zero => intro i _; exact Nat.le_refl _
    | succ d ih =>
      intro i hi
      have hstep : choose n i ≤ choose n (i + 1) := by
        have heq := choose_succ_mul n i (by omega)
        have hcomp : i + 1 ≤ n - i := by omega
        have hmul : (i + 1) * choose n i ≤ (n - i) * choose n i :=
          Nat.mul_le_mul_right (choose n i) hcomp
        rw [← heq] at hmul
        exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos i)
      have hrest := ih (i + 1) (by omega)
      have hrew : i + 1 + d = i + (d + 1) := by omega
      rw [hrew] at hrest
      exact Nat.le_trans hstep hrest
  · suffices hdn : ∀ d, ∀ i, n / 2 ≤ i → i + d ≤ n → choose n (i + d) ≤ choose n i by
      have := hdn (j - n / 2) (n / 2) (Nat.le_refl _) (by omega)
      rwa [Nat.add_sub_of_le (by omega : n / 2 ≤ j)] at this
    intro d
    induction d with
    | zero => intro i _ _; exact Nat.le_refl _
    | succ d ih =>
      intro i hi hid
      have hstep : choose n (i + 1) ≤ choose n i := by
        have heq := choose_succ_mul n i (by omega)
        have hcomp : n - i ≤ i + 1 := by omega
        have hmul : (n - i) * choose n i ≤ (i + 1) * choose n i :=
          Nat.mul_le_mul_right (choose n i) hcomp
        rw [← heq] at hmul
        exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos i)
      have hrest := ih (i + 1) (by omega) (by omega)
      have hrew : i + 1 + d = i + (d + 1) := by omega
      rw [hrew] at hrest
      exact Nat.le_trans hrest hstep

/-- Pure-integer Nair exponential lower bound: `2^(n - 1) ≤ L0 n` for all `n ≥ 1`. -/
theorem L0_ge_two_pow {n : Nat} (hn : 1 ≤ n) : 2 ^ (n - 1) ≤ L0 n := by
  let a := (n - 1) / 2
  let b := (n - 1) - a
  have hab : a + b + 1 = n := by omega
  have hdvd : (a + b + 1) * choose (a + b) a ∣ L0 (a + b + 1) := nair_divisibility a b
  rw [hab] at hdvd
  have hle_L0 : n * choose (n - 1) ((n - 1) / 2) ≤ L0 n := by
    have hab' : a + b = n - 1 := by omega
    rw [hab'] at hdvd
    exact Nat.le_of_dvd (L0_pos n) hdvd
  have hsum : 2 ^ (n - 1) ≤ n * choose (n - 1) ((n - 1) / 2) := by
    rw [← sumRange_choose_eq_two_pow (n - 1)]
    have hconst : ∀ m c, sumRange (fun _ => c) m = m * c := by
      intro m c
      induction m with
      | zero => simp [sumRange]
      | succ m ihm => simp [sumRange, ihm, Nat.succ_mul]
    have hrew : n - 1 + 1 = n := by omega
    rw [hrew, ← hconst n (choose (n - 1) ((n - 1) / 2))]
    exact sumRange_le_sumRange n (fun j hj => choose_le_central (n - 1) j (by omega))
  exact Nat.le_trans hsum hle_L0

/-- Exponential lower bound on `k * M_k^*`: `2^(k - 2) ≤ k * M_k^*` for all `k ≥ 2`. -/
theorem k_mul_MStar_ge_two_pow {k : Nat} (hk : 2 ≤ k) :
    2 ^ (k - 2) ≤ k * MStar k := by
  have h1 : 2 ^ (k - 2) ≤ L0 (k - 1) := by
    have := L0_ge_two_pow (n := k - 1) (by omega)
    have hsub : k - 1 - 1 = k - 2 := by omega
    rwa [hsub] at this
  have h2 : L0 (k - 1) ≤ k * MStar k :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) (MStar_pos k)) (L0_dvd_k_mul_MStar (by omega))
  exact Nat.le_trans h1 h2

/-- Part 1 Core Theorem D: `nearly_crt_intermediate_corridor_kill`
    Unconditional exponential kill of ALL `Q`-deficient CRT shifts (`M_k^* ∣ Q * (m - n)`):
    If `k ≥ 2`, `n < m`, `Q ≥ 1`, `M_k^* ∣ Q * (m - n)`, and `Q * (Q - 1) * (n + k) < 2^(k - 2)`,
    then `L_k(m) ≠ L_k(n)`. -/
theorem nearly_crt_intermediate_corridor_kill {m n k Q : Nat} (hk : 2 ≤ k) (hnm : n < m)
    (hQ : 1 ≤ Q) (hdiv : MStar k ∣ Q * (m - n))
    (hcorr : Q * (Q - 1) * (n + k) < 2 ^ (k - 2)) :
    lcmBlock m k ≠ lcmBlock n k := by
  intro hlcm
  have hlin := nearly_crt_linear_bound (by omega) hnm hQ hdiv hlcm
  have hmul : Q * (k * (m - n)) ≤ Q * ((Q - 1) * (n + k)) := Nat.mul_le_mul_left Q hlin
  have hM : k * MStar k ≤ Q * (k * (m - n)) := by
    have hd : MStar k ≤ Q * (m - n) := Nat.le_of_dvd (Nat.mul_pos hQ (by omega)) hdiv
    calc k * MStar k ≤ k * (Q * (m - n)) := Nat.mul_le_mul_left k hd
      _ = Q * (k * (m - n)) := by ac_rfl
  have hexp := k_mul_MStar_ge_two_pow hk
  have hfin : 2 ^ (k - 2) ≤ Q * (Q - 1) * (n + k) := by
    calc 2 ^ (k - 2) ≤ k * MStar k := hexp
      _ ≤ Q * (k * (m - n)) := hM
      _ ≤ Q * ((Q - 1) * (n + k)) := hmul
      _ = Q * (Q - 1) * (n + k) := by ac_rfl
  omega

/-- Polynomial corridor corollary: if `Q ≤ k^A`, `n + k ≤ k^B`, and `k^(2A + B) < 2^(k - 2)`,
    then `L_k(m) ≠ L_k(n)`. -/
theorem nearly_crt_poly_corridor_kill {m n k Q A B : Nat} (hk : 2 ≤ k) (hnm : n < m)
    (hQ : 1 ≤ Q) (hQA : Q ≤ k ^ A) (hnB : n + k ≤ k ^ B)
    (hdiv : MStar k ∣ Q * (m - n)) (hthresh : k ^ (2 * A + B) < 2 ^ (k - 2)) :
    lcmBlock m k ≠ lcmBlock n k := by
  apply nearly_crt_intermediate_corridor_kill hk hnm hQ hdiv
  have hQ1 : Q - 1 ≤ k ^ A := Nat.le_trans (Nat.sub_le Q 1) hQA
  have hprod : Q * (Q - 1) * (n + k) ≤ k ^ (2 * A + B) := by
    calc Q * (Q - 1) * (n + k)
        ≤ k ^ A * k ^ A * k ^ B := Nat.mul_le_mul (Nat.mul_le_mul hQA hQ1) hnB
      _ = k ^ (A + A + B) := by rw [Nat.pow_add, Nat.pow_add]
      _ = k ^ (2 * A + B) := by congr 1; omega
  exact Nat.lt_of_le_of_lt hprod hthresh

private theorem pow_five_lt_two_pow_sub_two : ∀ k, 26 ≤ k → k ^ 5 < 2 ^ (k - 2) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h26 : k + 1 = 26
    · rw [h26]; decide
    · have hk26 : 26 ≤ k := by omega
      have hprev := ih hk26
      have hpow : 2 ^ (k + 1 - 2) = 2 * 2 ^ (k - 2) := by
        have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hstep : (k + 1) ^ 5 ≤ 2 * k ^ 5 := by
        have h1 : (k + 1) ^ 5 = k ^ 5 + 5 * k ^ 4 + 10 * k ^ 3 + 10 * k ^ 2 + 5 * k + 1 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          have : ∀ x : Nat, (x + 1) * (x + 1) = x * x + 2 * x + 1 := fun x => by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
          have h2 : (k + 1) * (k + 1) * (k + 1) * (k + 1) * (k + 1) =
              ((k * k + 2 * k + 1) * (k * k + 2 * k + 1)) * (k + 1) := by
            rw [← this k]; ac_rfl
          rw [h2]
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have a1 : k * k * (k * k) * k = k * k * k * k * k := by ac_rfl
          have a2 : k * k * (2 * k) * k = 2 * (k * k * k * k) := by ac_rfl
          have a3 : 2 * k * (k * k) * k = 2 * (k * k * k * k) := by ac_rfl
          have a4 : 2 * k * (2 * k) * k = 4 * (k * k * k) := by ac_rfl
          have a5 : k * k * (k * k) = k * k * k * k := by ac_rfl
          have a6 : k * k * (2 * k) = 2 * (k * k * k) := by ac_rfl
          have a7 : 2 * k * (k * k) = 2 * (k * k * k) := by ac_rfl
          have a8 : 2 * k * (2 * k) = 4 * (k * k) := by ac_rfl
          have a10 : 2 * k * k = 2 * (k * k) := by ac_rfl
          rw [a1, a2, a3, a4, a5, a6, a7, a8, a10]
          omega
        rw [h1]
        have hk3 : 10 * k ^ 3 ≤ k ^ 4 := by
          have : 10 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right (k ^ 3) (by omega)
          rwa [Nat.mul_comm k, ← Nat.pow_succ] at this
        have hk2 : 10 * k ^ 2 ≤ k ^ 3 := by
          have : 10 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) (by omega)
          rwa [Nat.mul_comm k, ← Nat.pow_succ] at this
        have hk1 : 5 * k + 1 ≤ k ^ 2 := by
          have : 6 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
          have hp2 : k ^ 2 = k * k := by simp [Nat.pow_succ, Nat.pow_zero]
          omega
        have hk4_le : 7 * k ^ 4 ≤ k ^ 5 := by
          have : 7 * k ^ 4 ≤ k * k ^ 4 := Nat.mul_le_mul_right (k ^ 4) (by omega)
          rwa [Nat.mul_comm k, ← Nat.pow_succ] at this
        have hk3_le : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        have hk2_le : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        omega
      omega

/-- Concrete Single-Prime-Deficient Cubic Corridor Kill:
    For ALL `k ≥ 26`, ANY prime `p ≤ k`, and ANY `n + k ≤ k^3`:
    if `M_k^* ∣ p * (m - n)` and `n < m`, then `L_k(m) ≠ L_k(n)` unconditionally! -/
theorem single_prime_corridor_kill_cubic {m n k p : Nat} (hk : 26 ≤ k) (hnm : n < m)
    (hp : IsPrime p) (hpk : p ≤ k) (hcorr : n + k ≤ k ^ 3)
    (hdiv : MStar k ∣ p * (m - n)) : lcmBlock m k ≠ lcmBlock n k := by
  have h1 : p ≤ k ^ 1 := by simpa [Nat.pow_one] using hpk
  exact nearly_crt_poly_corridor_kill (A := 1) (B := 3) (by omega) hnm hp.pos h1 hcorr hdiv
    (pow_five_lt_two_pow_sub_two k hk)

/-! ## Section 5: Part 2 — Prime Shifts (`D = p`) and Prime-Power Shifts (`D = q^a`, `D = 2^a`) -/

/-- Part 2 Core Theorem A: `prime_power_shift_valuation_identity`
    If `q` is prime, `m = n + q^a` with `k ≤ q^a`, and `L_k(m) = L_k(n)`,
    then `v_q(P_k(m)) = v_q(P_k(n))` (i.e. `E_q = 0`). -/
theorem prime_power_shift_valuation_identity {m n k q a : Nat} (hq : IsPrime q) (hk : 1 ≤ k)
    (hge : k ≤ q ^ a) (hshift : m = n + q ^ a) (hlcm : lcmBlock m k = lcmBlock n k) :
    padicVal q (prodBlock m k) = padicVal q (prodBlock n k) := by
  have hnm : n ≤ m := by omega
  have hmn : m - n = q ^ a := by omega
  have hvD : padicVal q (m - n) = a := by rw [hmn, padicVal_pow hq.two_le]
  have he_le : padicVal q (L0 (k - 1)) ≤ a := by
    by_cases hgt : a < padicVal q (L0 (k - 1))
    · exfalso
      have hlt : q ^ (a + 1) < k := (pow_succ_lt_iff_le_padicVal_L0 hq hk).mpr hgt
      have hpow : q ^ a ≤ q ^ (a + 1) := Nat.pow_le_pow_right hq.pos (Nat.le_succ a)
      omega
    · omega
  have h1 := universal_valuation_spectrum hq hk hnm hlcm
  have h2 := universal_valuation_spectrum_symm hq hk hnm hlcm
  rw [hvD] at h1 h2
  have hsub : padicVal q (L0 (k - 1)) - max a (padicVal q k) = 0 := by omega
  rw [hsub, Nat.add_zero] at h1 h2
  omega

/-- Part 2 Core Theorem B: `pow2_shift_valuation_identity`
    For a power-of-2 shift `D = 2^a ≥ k`, if `L_k(m) = L_k(n)`, then:
    1. `v_2(P_k(m)) = v_2(P_k(n))` (i.e. `E_2 = 0`);
    2. `2^(v_2(L_0(k-1))) * P_k(m) ∣ L_0(k-1) * P_k(n)`;
    3. `2^(v_2(L_0(k-1))) * (m + k)^k ≤ L_0(k-1) * (n + k)^k`. -/
theorem pow2_shift_valuation_identity {m n k a : Nat} (hk : 1 ≤ k)
    (hge : k ≤ 2 ^ a) (hshift : m = n + 2 ^ a) (hlcm : lcmBlock m k = lcmBlock n k) :
    padicVal 2 (prodBlock m k) = padicVal 2 (prodBlock n k) ∧
    2 ^ padicVal 2 (L0 (k - 1)) * prodBlock m k ∣ L0 (k - 1) * prodBlock n k ∧
    2 ^ padicVal 2 (L0 (k - 1)) * (m + k) ^ k ≤ L0 (k - 1) * (n + k) ^ k := by
  have hE2 := prime_power_shift_valuation_identity isPrime_two hk hge hshift hlcm
  have hnm : n ≤ m := by omega
  have hdvd : 2 ^ padicVal 2 (L0 (k - 1)) * prodBlock m k ∣ L0 (k - 1) * prodBlock n k := by
    rw [dvd_iff_forall_prime_padicVal_le
        (Nat.mul_pos (Nat.pow_pos (by decide)) (prodBlock_pos m k))
        (Nat.mul_pos (L0_pos (k - 1)) (prodBlock_pos n k))]
    intro p hp
    rw [padicVal_mul hp (Nat.pow_pos (by decide)) (prodBlock_pos m k),
        padicVal_mul hp (L0_pos (k - 1)) (prodBlock_pos n k)]
    by_cases hp2 : p = 2
    · subst hp2
      rw [padicVal_pow (by decide), hE2]
      exact Nat.le_refl _
    · rw [padicVal_pow_prime_ne hp isPrime_two hp2, Nat.zero_add]
      have hspec := universal_valuation_spectrum hp hk hnm hlcm
      omega
  have hP_le : 2 ^ padicVal 2 (L0 (k - 1)) * prodBlock m k ≤ L0 (k - 1) * prodBlock n k :=
    Nat.le_of_dvd (Nat.mul_pos (L0_pos (k - 1)) (prodBlock_pos n k)) hdvd
  have hrat : 2 ^ padicVal 2 (L0 (k - 1)) * (m + k) ^ k ≤ L0 (k - 1) * (n + k) ^ k := by
    have h1 := pow_mul_prodBlock_le (k := k) hnm
    have h2 : (2 ^ padicVal 2 (L0 (k - 1)) * (m + k) ^ k) * prodBlock n k ≤
        (L0 (k - 1) * (n + k) ^ k) * prodBlock n k := by
      calc (2 ^ padicVal 2 (L0 (k - 1)) * (m + k) ^ k) * prodBlock n k
          = 2 ^ padicVal 2 (L0 (k - 1)) * ((m + k) ^ k * prodBlock n k) := by ac_rfl
        _ ≤ 2 ^ padicVal 2 (L0 (k - 1)) * ((n + k) ^ k * prodBlock m k) :=
            Nat.mul_le_mul_left _ h1
        _ = (n + k) ^ k * (2 ^ padicVal 2 (L0 (k - 1)) * prodBlock m k) := by ac_rfl
        _ ≤ (n + k) ^ k * (L0 (k - 1) * prodBlock n k) := Nat.mul_le_mul_left _ hP_le
        _ = (L0 (k - 1) * (n + k) ^ k) * prodBlock n k := by ac_rfl
    exact le_of_mul_le_mul_right_nat h2 (prodBlock_pos n k)
  exact ⟨hE2, hdvd, hrat⟩

/-- Part 2 Core Theorem C: `prime_power_shift_valuation_cap`
    If `q` is prime, `m = n + q^a` with `k ≤ q^a`, and `L_k(m) = L_k(n)`,
    then `¬ (q^(a + 1) ∣ L_k(n))` AND `¬ (q^(a + 1) ∣ L_k(m))` (i.e. `v_q(L_k(n)) ≤ a`). -/
theorem prime_power_shift_valuation_cap {m n k q a : Nat} (hq : IsPrime q) (ha : 1 ≤ a)
    (hge : k ≤ q ^ a) (hshift : m = n + q ^ a) (hlcm : lcmBlock m k = lcmBlock n k) :
    ¬ (q ^ (a + 1) ∣ lcmBlock n k) ∧ ¬ (q ^ (a + 1) ∣ lcmBlock m k) := by
  have hnot_n : ¬ (q ^ (a + 1) ∣ lcmBlock n k) := by
    intro hdvd
    rw [pow_dvd_lcmBlock_iff hq (by omega)] at hdvd
    rcases hdvd with ⟨i0, hi0_1, hi0_k, hdi0⟩
    have hdvd_m : q ^ (a + 1) ∣ lcmBlock m k := by
      rw [hlcm, pow_dvd_lcmBlock_iff hq (by omega)]
      exact ⟨i0, hi0_1, hi0_k, hdi0⟩
    rw [pow_dvd_lcmBlock_iff hq (by omega)] at hdvd_m
    rcases hdvd_m with ⟨i1, hi1_1, hi1_k, hdi1⟩
    have hqa_0 : q ^ a ∣ (n + i0) := Nat.dvd_trans (Nat.pow_dvd_pow q (Nat.le_succ a)) hdi0
    have hqa_1 : q ^ a ∣ (n + i1) := by
      have h1 : q ^ a ∣ (m + i1) := Nat.dvd_trans (Nat.pow_dvd_pow q (Nat.le_succ a)) hdi1
      have hrew : m + i1 = (n + i1) + q ^ a := by omega
      rw [hrew] at h1
      exact dvd_of_dvd_add_right_nat (Nat.dvd_refl (q ^ a)) h1
    have heq_i : i0 = i1 := by
      by_cases hlt : i0 < i1
      · exfalso
        have hdiff : q ^ a ∣ (i1 - i0) := by
          have hrew : n + i1 = (n + i0) + (i1 - i0) := by omega
          rw [hrew] at hqa_1
          exact dvd_of_dvd_add_left_nat hqa_0 hqa_1
        have hle := Nat.le_of_dvd (by omega) hdiff
        omega
      · by_cases hgt : i1 < i0
        · exfalso
          have hdiff : q ^ a ∣ (i0 - i1) := by
            have hrew : n + i0 = (n + i1) + (i0 - i1) := by omega
            rw [hrew] at hqa_0
            exact dvd_of_dvd_add_left_nat hqa_1 hqa_0
          have hle := Nat.le_of_dvd (by omega) hdiff
          omega
        · omega
    subst heq_i
    have hrew : m + i0 = (n + i0) + q ^ a := by omega
    rw [hrew] at hdi1
    have hcontra : q ^ (a + 1) ∣ q ^ a := dvd_of_dvd_add_left_nat hdi0 hdi1
    have hle : q ^ (a + 1) ≤ q ^ a := Nat.le_of_dvd (Nat.pow_pos hq.pos) hcontra
    have hlt : q ^ a < q ^ (a + 1) := by
      rw [Nat.pow_succ]
      have hpos : 0 < q ^ a := Nat.pow_pos hq.pos
      have hq2 := hq.two_le
      have : q ^ a * 2 ≤ q ^ a * q := Nat.mul_le_mul_left (q ^ a) hq2
      omega
    omega
  exact ⟨hnot_n, by rwa [hlcm]⟩

/-- Part 2 Corollary: `prime_shift_valuation_cap`
    For a single prime shift `D = p ≥ k`, if `L_k(m) = L_k(n)`, then:
    `v_p(P_k(m)) = v_p(P_k(n))`, `¬ (p^2 ∣ L_k(n))`, and `¬ (p^2 ∣ L_k(m))`. -/
theorem prime_shift_valuation_cap {m n k p : Nat} (hp : IsPrime p) (hk : 1 ≤ k)
    (hge : k ≤ p) (hshift : m = n + p) (hlcm : lcmBlock m k = lcmBlock n k) :
    padicVal p (prodBlock m k) = padicVal p (prodBlock n k) ∧
    ¬ (p ^ 2 ∣ lcmBlock n k) ∧ ¬ (p ^ 2 ∣ lcmBlock m k) := by
  have hge1 : k ≤ p ^ 1 := by simpa [Nat.pow_one] using hge
  have hshift1 : m = n + p ^ 1 := by simpa [Nat.pow_one] using hshift
  have hval := prime_power_shift_valuation_identity hp hk hge1 hshift1 hlcm
  have hcap := prime_power_shift_valuation_cap hp (Nat.le_refl 1) hge1 hshift1 hlcm
  exact ⟨hval, hcap.1, hcap.2⟩

/-- Part 2 Core Theorem D: `prime_power_shift_no_fixed_point`
    For any prime-power shift `m = n + q^a`, for EVERY index `i`:
    `gcd(m + i, n + i) ∣ q^a`, so NO prime `r ≠ q` can divide both `m + i` and `n + i`. -/
theorem prime_power_shift_no_fixed_point {m n q a i : Nat} (hq : IsPrime q)
    (hshift : m = n + q ^ a) :
    Nat.gcd (m + i) (n + i) ∣ q ^ a ∧
    ∀ r, IsPrime r → r ≠ q → ¬ (r ∣ (m + i) ∧ r ∣ (n + i)) := by
  have hgcd : Nat.gcd (m + i) (n + i) ∣ q ^ a := by
    have h1 : Nat.gcd (m + i) (n + i) ∣ (m + i) := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (m + i) (n + i) ∣ (n + i) := Nat.gcd_dvd_right _ _
    have hrew : m + i = (n + i) + q ^ a := by omega
    have h1' : Nat.gcd (m + i) (n + i) ∣ (n + i) + q ^ a := hrew ▸ h1
    exact dvd_of_dvd_add_left_nat h2 h1'
  refine ⟨hgcd, fun r hr hne ⟨hrm, hrn⟩ => ?_⟩
  have hrd : r ∣ q ^ a := Nat.dvd_trans (Nat.dvd_gcd hrm hrn) hgcd
  have hrq : r ∣ q := hr.dvd_pow hrd
  rcases hq.2 r hrq with h1 | h2
  · exact hr.ne_one h1
  · exact hne h2

/-- Part 2 Core Theorem E: `prime_shift_W_p_unique_multiple`
    For a prime shift `D = p > k`, every nonzero offset `1 ≤ t < k` satisfies
    `gcd(p, p + t) = 1` and `gcd(p, p - t) = 1`: `t = 0` is the unique `p`-divisible term in `W_p`. -/
theorem prime_shift_W_p_unique_multiple {p k t : Nat} (hp : IsPrime p)
    (hkp : k < p) (ht1 : 1 ≤ t) (htk : t < k) :
    Nat.gcd p (p + t) = 1 ∧ Nat.gcd p (p - t) = 1 := by
  constructor
  · rcases gcd_eq_one_or_dvd_of_prime hp (a := p + t) with h1 | hd
    · exact h1
    · exfalso
      have hpt : p ∣ t := dvd_of_dvd_add_left_nat (Nat.dvd_refl p) hd
      have hle := Nat.le_of_dvd (by omega) hpt
      omega
  · rcases gcd_eq_one_or_dvd_of_prime hp (a := p - t) with h1 | hd
    · exact h1
    · exfalso
      have hrew : p = (p - t) + t := by omega
      have hpt : p ∣ t := by
        have hp_dvd : p ∣ (p - t) + t := by rw [← hrew]; exact Nat.dvd_refl p
        exact dvd_of_dvd_add_left_nat hd hp_dvd
      have hle := Nat.le_of_dvd (by omega) hpt
      omega

end Erdos677NearlyCRT

/-! ## Axiom Audit (zero sorry, zero custom axioms, zero native_decide) -/
