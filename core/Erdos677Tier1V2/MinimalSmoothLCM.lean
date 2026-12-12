/-
  Erdős Problem #677 — Minimal-Smooth-LCM Structural Family
  =========================================================
  Pure `Init`-only Lean 4.14.0 formalization (zero Mathlib, zero `sorry`,
  zero custom `axiom`, zero `native_decide`).

  Proves unconditionally:
    1. Exact residue-class exclusion (`minimal_smooth_mod_iff`) and unique
       residue when `k + 1 = p^(e_p(k)+1)` (`unique_residue_when_k_eq_pred_pow`).
    2. Individual smooth ceiling (`Sk_dvd_Lk0`, `Sk_le_Lk0`) and the exact
       zero-loss smooth-part ceiling (`prod_Sk_dvd_factorial_mul_Lk0_div_k`):
         ∏_{i=1}^k S_k(m+i) ∣ k! * (L_k(0) / k).
    3. Universal divisibility (`factorial_mul_Lk0_div_k_dvd_Sk_two_k_sub_one_fact`):
         k! * (L_k(0) / k) ∣ S_k((2k - 1)!).
    4. Exact block-ratio ceiling (`minimal_smooth_ratio_bound`):
         (m + k)^k * k ≤ (n + k)^k * L_k(0).
    5. Zero-loss shift-window divisibility (`shift_window_dvd`) and the
       unconditional zero-loss shift lower bound (`zero_loss_shift_lower_bound`):
         C_k * ∏_{i=1}^k (m+i) ≤ ∏_{t=-(k-1)}^{k-1} (D+t) < D^(2k-1),
         and in particular (m + 1)^k < D^(2k - 1) for all k ≥ 2.
    6. Unconditional elimination of all minimal-smooth-LCM collisions for
       k = 1, 2, 3 (`no_collision_k1`, `no_collision_k2`, `no_collision_k3`).
-/

namespace Erdos677MinimalSmoothLCM

/-! ## Section 1: Pure `Init` Arithmetic Helpers -/

theorem nat_le_mul_self (n : Nat) : n ≤ n * n := by
  cases n with
  | zero => simp
  | succ k =>
    calc k + 1 = (k + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left _ (by omega)

theorem nat_div_pos {a b : Nat} (hba : b ≤ a) (hb : b > 0) : a / b ≥ 1 := by
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a hb
  cases hq : a / b with
  | zero => rw [hq, Nat.mul_zero, Nat.zero_add] at h1; omega
  | succ k => omega

theorem nat_div_le_div_right {a b c : Nat} (hab : a ≤ b) : a / c ≤ b / c := by
  cases c with
  | zero => simp
  | succ c =>
    have hc : c + 1 > 0 := Nat.succ_pos c
    have h1 := Nat.div_add_mod a (c + 1)
    have h2 := Nat.div_add_mod b (c + 1)
    have hm1 := Nat.mod_lt a hc
    have hm2 := Nat.mod_lt b hc
    apply Classical.byContradiction
    intro hgt
    have hge : b / (c + 1) + 1 ≤ a / (c + 1) := by omega
    have hmul : (c + 1) * (b / (c + 1) + 1) ≤ (c + 1) * (a / (c + 1)) :=
      Nat.mul_le_mul_left (c + 1) hge
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

theorem nat_le_of_mul_le_mul_right {a b c : Nat} (h : a * c ≤ b * c) (hc : c > 0) : a ≤ b := by
  apply Classical.byContradiction
  intro hgt
  have hlt : b < a := by omega
  have : b * c < a * c := Nat.mul_lt_mul_of_pos_right hlt hc
  omega

theorem nat_dvd_sub {d a b : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ a - b := by
  rcases ha with ⟨qa, rfl⟩
  rcases hb with ⟨qb, rfl⟩
  refine ⟨qa - qb, ?_⟩
  rw [Nat.mul_sub_left_distrib]

theorem nat_sub_mul (a b c : Nat) : (a - b) * c = a * c - b * c :=
  Nat.mul_sub_right_distrib a b c

theorem nat_strong_ind {P : Nat → Prop} (step : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  have haux : ∀ k, ∀ m, m < k → P m := by
    intro k
    induction k with
    | zero => intro m hm; omega
    | succ k ih =>
      intro m hm
      by_cases hlt : m < k
      · exact ih m hlt
      · have heq : m = k := by omega
        subst heq
        exact step m ih
  exact haux (n + 1) n (Nat.lt_succ_self n)

theorem dvd_of_gcd_one_mul_left {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  have h1 : a ∣ a * c := Nat.dvd_mul_right a c
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 hdvd
  rw [Nat.mul_comm a c, Nat.mul_comm b c, Nat.gcd_mul_left, hcop, Nat.mul_one] at h2
  exact h2

theorem dvd_mul_of_coprime {a b c : Nat} (ha : a ∣ c) (hb : b ∣ c) (hcop : Nat.gcd a b = 1) :
    a * b ∣ c := by
  rcases ha with ⟨k, rfl⟩
  have hbk : b ∣ k := dvd_of_gcd_one_mul_left (by rw [Nat.gcd_comm]; exact hcop) hb
  rcases hbk with ⟨m, rfl⟩
  exact ⟨m, by rw [Nat.mul_assoc]⟩

/-! ## Section 2: Primality and Euclid's Lemma -/

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def hasDivisorFromAux (n d : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivisorFromAux n (d + 1) fuel

def isPrimeB (p : Nat) : Bool :=
  if p < 2 then false else !hasDivisorFromAux p 2 p

theorem hasDivisorFromAux_false_iff (n d fuel : Nat) (hd : d ≥ 2) (hfuel : n ≤ d + fuel) :
    hasDivisorFromAux n d fuel = false ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    unfold hasDivisorFromAux
    constructor
    · intro _ k hk hkk
      have hdd : d < d * d := by
        calc d = d * 1 := (Nat.mul_one d).symm
          _ < d * d := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hkk' : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · intro _; rfl
  | succ fuel' ih =>
    unfold hasDivisorFromAux
    split
    · rename_i hgt
      constructor
      · intro _ k hk hkk
        have : d * d ≤ k * k := Nat.mul_le_mul hk hk
        omega
      · intro _; rfl
    · rename_i hle
      have hle' : d * d ≤ n := Nat.le_of_not_lt hle
      split
      · rename_i hmod
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
        constructor
        · intro h; contradiction
        · intro hall; exact absurd hdvd (hall d (Nat.le_refl d) hle')
      · rename_i hmod
        have hndvd : ¬ (d ∣ n) := by
          intro hdvd
          have : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [this] at hmod
        rw [ih (d + 1) (by omega) (by omega)]
        constructor
        · intro hall k hk hkk
          by_cases heq : k = d
          · subst heq; exact hndvd
          · exact hall k (by omega) hkk
        · intro hall k hk hkk
          exact hall k (by omega) hkk

theorem isPrimeB_eq_true_iff (p : Nat) : isPrimeB p = true ↔ IsPrime p := by
  unfold isPrimeB IsPrime
  by_cases hp : p < 2
  · simp [hp]; omega
  · simp only [hp, ↓reduceIte, Bool.not_eq_true']
    rw [hasDivisorFromAux_false_iff p 2 p (by omega) (by omega)]
    constructor
    · intro hall
      refine ⟨by omega, fun d hdvd => ?_⟩
      by_cases hd0 : d = 0
      · subst hd0; rcases hdvd with ⟨k, hk⟩; simp at hk; omega
      · by_cases hd1 : d = 1
        · exact Or.inl hd1
        · by_cases hdp : d = p
          · exact Or.inr hdp
          · exfalso
            rcases hdvd with ⟨q, hq⟩
            have hq2 : q ≥ 2 := by
              by_cases hq0 : q = 0
              · subst hq0; simp at hq; omega
              · by_cases hq1 : q = 1
                · subst hq1; simp at hq; exact absurd hq.symm hdp
                · omega
            have hd2 : d ≥ 2 := by omega
            by_cases hdq : d ≤ q
            · have hdd : d * d ≤ p := by
                rw [hq]; exact Nat.mul_le_mul_left d hdq
              exact hall d hd2 hdd ⟨q, hq⟩
            · have hqd : q ≤ d := Nat.le_of_not_le hdq
              have hqq : q * q ≤ p := by
                rw [hq]; exact Nat.mul_le_mul_right q hqd
              exact hall q hq2 hqq ⟨d, by rw [Nat.mul_comm]; exact hq⟩
    · intro ⟨_, hall⟩ k hk hkk hdvd
      rcases hall k hdvd with rfl | rfl
      · omega
      · have : k < k * k := by
          calc k = k * 1 := (Nat.mul_one k).symm
            _ < k * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega

theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hndvd : ¬ (p ∣ a)) :
    Nat.gcd p a = 1 := by
  have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hdvd with h1 | hp'
  · exact h1
  · exfalso
    apply hndvd
    rw [← hp']
    exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    exact dvd_of_gcd_one_mul_left (prime_coprime_of_not_dvd hp ha) h

theorem exists_prime_dvd {n : Nat} (hn : n ≥ 2) : ∃ p, IsPrime p ∧ p ∣ n := by
  refine nat_strong_ind (P := fun m => m ≥ 2 → ∃ p, IsPrime p ∧ p ∣ m) ?_ n hn
  intro m ih hm
  by_cases hp : isPrimeB m = true
  · exact ⟨m, (isPrimeB_eq_true_iff m).mp hp, Nat.dvd_refl m⟩
  · have hhas : hasDivisorFromAux m 2 m = true := by
      unfold isPrimeB at hp
      have hnotlt : ¬ m < 2 := by omega
      simp [hnotlt] at hp
      exact hp
    have hex : ∃ k, 2 ≤ k ∧ k * k ≤ m ∧ k ∣ m := by
      apply Classical.byContradiction
      intro hall
      have hfalse : hasDivisorFromAux m 2 m = false := by
        rw [hasDivisorFromAux_false_iff m 2 m (by omega) (by omega)]
        intro k hk hkk hdvd
        exact hall ⟨k, hk, hkk, hdvd⟩
      rw [hfalse] at hhas; contradiction
    rcases hex with ⟨k, hk2, hkk, hkdvd⟩
    have hklt : k < m := by
      have : k < k * k := by
        calc k = k * 1 := (Nat.mul_one k).symm
          _ < k * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    rcases ih k hklt hk2 with ⟨p, hpp, hpk⟩
    exact ⟨p, hpp, Nat.dvd_trans hpk hkdvd⟩

/-! ## Section 3: `ep` ($\lfloor \log_p k \rfloor$) and `vp` ($p$-adic valuation) -/

def epAux (p k fuel : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
    if k < p then 0 else 1 + epAux p (k / p) fuel'

def ep (p k : Nat) : Nat := epAux p k k

theorem epAux_spec (p k fuel : Nat) (hp : p ≥ 2) (hk : k ≥ 1) (hfuel : k ≤ fuel) :
    p ^ epAux p k fuel ≤ k ∧ k < p ^ (epAux p k fuel + 1) := by
  induction fuel generalizing k with
  | zero => omega
  | succ fuel' ih =>
    unfold epAux
    by_cases hlt : k < p
    · simp only [hlt, ↓reduceIte]
      rw [Nat.pow_zero, Nat.zero_add, Nat.pow_one]
      exact ⟨hk, hlt⟩
    · simp only [hlt, ↓reduceIte]
      have hkdiv_pos : k / p ≥ 1 := nat_div_pos (by omega) (by omega)
      have hkdiv_lt : k / p < k := Nat.div_lt_self (by omega) (by omega)
      have ⟨h1, h2⟩ := ih (k / p) hkdiv_pos (by omega)
      constructor
      · rw [Nat.add_comm, Nat.pow_succ]
        have hmul : p ^ epAux p (k / p) fuel' * p ≤ (k / p) * p :=
          Nat.mul_le_mul_right p h1
        have hdiv : (k / p) * p ≤ k := by
          rw [Nat.mul_comm]; exact Nat.mul_div_le k p
        exact Nat.le_trans hmul hdiv
      · rw [Nat.add_comm 1, Nat.add_assoc, Nat.pow_succ]
        have hlt' : (k / p) + 1 ≤ p ^ (epAux p (k / p) fuel' + 1) := h2
        have hmul : ((k / p) + 1) * p ≤ p ^ (epAux p (k / p) fuel' + 1) * p :=
          Nat.mul_le_mul_right p hlt'
        have hrem : k < ((k / p) + 1) * p := by
          have := Nat.div_add_mod k p
          have := Nat.mod_lt k (by omega : 0 < p)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / p) p]
          omega
        exact Nat.lt_of_lt_of_le hrem hmul

theorem pow_ep_le {p k : Nat} (hp : p ≥ 2) (hk : k ≥ 1) : p ^ ep p k ≤ k :=
  (epAux_spec p k k hp hk (Nat.le_refl k)).1

theorem lt_pow_ep_succ {p k : Nat} (hp : p ≥ 2) (hk : k ≥ 1) : k < p ^ (ep p k + 1) :=
  (epAux_spec p k k hp hk (Nat.le_refl k)).2

def vpAux (p n fuel : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
    if n % p == 0 then 1 + vpAux p (n / p) fuel' else 0

def vp (p n : Nat) : Nat := vpAux p n n

theorem vpAux_spec (p n fuel : Nat) (hp : p ≥ 2) (hn : n ≥ 1) (hfuel : n ≤ fuel) :
    p ^ vpAux p n fuel ∣ n ∧ ¬ (p ^ (vpAux p n fuel + 1) ∣ n) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel' ih =>
    unfold vpAux
    by_cases hmod : n % p = 0
    · simp only [hmod, beq_self_eq_true, ↓reduceIte]
      have hndiv_pos : n / p ≥ 1 :=
        nat_div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)) (by omega)
      have hndiv_lt : n / p < n := Nat.div_lt_self (by omega) (by omega)
      have hmul_eq : (n / p) * p = n := by
        have := Nat.div_add_mod n p
        rw [hmod, Nat.add_zero, Nat.mul_comm] at this
        exact this
      have ⟨h1, h2⟩ := ih (n / p) hndiv_pos (by omega)
      constructor
      · rw [Nat.add_comm, Nat.pow_succ]
        have hstep : p ^ vpAux p (n / p) fuel' * p ∣ (n / p) * p := Nat.mul_dvd_mul_right h1 p
        rwa [hmul_eq] at hstep
      · intro hdvd
        apply h2
        rw [Nat.add_comm 1, Nat.add_assoc, Nat.pow_succ] at hdvd
        rcases hdvd with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have : (n / p) * p = (p ^ (vpAux p (n / p) fuel' + 1) * q) * p := by
          calc (n / p) * p = n := hmul_eq
            _ = p ^ (vpAux p (n / p) fuel' + 1) * p * q := hq
            _ = (p ^ (vpAux p (n / p) fuel' + 1) * q) * p := Nat.mul_right_comm _ _ _
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) this
    · have hbeq : (n % p == 0) = false := by simp [hmod]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.pow_zero, Nat.zero_add, Nat.pow_one]
      exact ⟨Nat.one_dvd n, fun hdvd => hmod (Nat.mod_eq_zero_of_dvd hdvd)⟩

theorem pow_vp_dvd {p n : Nat} (hp : p ≥ 2) (hn : n ≥ 1) : p ^ vp p n ∣ n :=
  (vpAux_spec p n n hp hn (Nat.le_refl n)).1

theorem not_pow_vp_succ_dvd {p n : Nat} (hp : p ≥ 2) (hn : n ≥ 1) : ¬ (p ^ (vp p n + 1) ∣ n) :=
  (vpAux_spec p n n hp hn (Nat.le_refl n)).2

theorem vp_ge_of_pow_dvd {p n r : Nat} (hp : p ≥ 2) (hn : n ≥ 1) (h : p ^ r ∣ n) : r ≤ vp p n := by
  apply Classical.byContradiction
  intro hlt
  have hge : vp p n + 1 ≤ r := by omega
  have hpow : p ^ (vp p n + 1) ∣ p ^ r := Nat.pow_dvd_pow p hge
  exact not_pow_vp_succ_dvd hp hn (Nat.dvd_trans hpow h)

theorem vp_lt_of_not_pow_dvd {p n r : Nat} (hp : p ≥ 2) (hn : n ≥ 1) (h : ¬ (p ^ r ∣ n)) : vp p n < r := by
  apply Classical.byContradiction
  intro hge
  have hle : r ≤ vp p n := by omega
  exact h (Nat.dvd_trans (Nat.pow_dvd_pow p hle) (pow_vp_dvd hp hn))

theorem vp_eq_iff {p n r : Nat} (hp : p ≥ 2) (hn : n ≥ 1) :
    vp p n = r ↔ (p ^ r ∣ n ∧ ¬ (p ^ (r + 1) ∣ n)) := by
  constructor
  · intro heq; subst heq; exact ⟨pow_vp_dvd hp hn, not_pow_vp_succ_dvd hp hn⟩
  · intro ⟨h1, h2⟩
    have hge := vp_ge_of_pow_dvd hp hn h1
    have hlt := vp_lt_of_not_pow_dvd hp hn h2
    omega

theorem vp_one {p : Nat} (hp : p ≥ 2) : vp p 1 = 0 := by
  rw [vp_eq_iff hp (by omega)]
  refine ⟨Nat.one_dvd 1, ?_⟩
  simp only [Nat.zero_add, Nat.pow_one]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

theorem vp_mul {p a b : Nat} (hp : IsPrime p) (ha : a ≥ 1) (hb : b ≥ 1) :
    vp p (a * b) = vp p a + vp p b := by
  have hp2 : p ≥ 2 := hp.1
  have hab : a * b ≥ 1 := Nat.mul_pos ha hb
  rw [vp_eq_iff hp2 hab]
  rcases pow_vp_dvd hp2 ha with ⟨qa, hqa⟩
  rcases pow_vp_dvd hp2 hb with ⟨qb, hqb⟩
  have hpa : ¬ (p ∣ qa) := by
    intro h
    apply not_pow_vp_succ_dvd hp2 ha
    rcases h with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [Nat.pow_succ, Nat.mul_assoc, ← ht, ← hqa]
  have hpb : ¬ (p ∣ qb) := by
    intro h
    apply not_pow_vp_succ_dvd hp2 hb
    rcases h with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [Nat.pow_succ, Nat.mul_assoc, ← ht, ← hqb]
  have hprod : a * b = p ^ (vp p a + vp p b) * (qa * qb) := by
    rw [Nat.pow_add]
    calc a * b = (p ^ vp p a * qa) * (p ^ vp p b * qb) := by rw [← hqa, ← hqb]
      _ = p ^ vp p a * p ^ vp p b * (qa * qb) := by
            rw [Nat.mul_assoc (p ^ vp p a), Nat.mul_left_comm qa, ← Nat.mul_assoc]
  constructor
  · exact ⟨qa * qb, hprod⟩
  · intro hdvd
    rw [hprod, Nat.pow_succ] at hdvd
    rcases hdvd with ⟨t, ht⟩
    have hppos : p ^ (vp p a + vp p b) > 0 := Nat.pow_pos (by omega)
    have hq : qa * qb = p * t := by
      apply Nat.eq_of_mul_eq_mul_left hppos
      rw [ht, Nat.mul_assoc]
    have hpab : p ∣ qa * qb := ⟨t, hq⟩
    rcases hp.dvd_mul hpab with h1 | h2
    · exact hpa h1
    · exact hpb h2

theorem vp_le_of_dvd {p a b : Nat} (hp : IsPrime p) (ha : a ≥ 1) (hb : b ≥ 1) (h : a ∣ b) :
    vp p a ≤ vp p b := by
  rcases h with ⟨c, rfl⟩
  have hc : c ≥ 1 := by
    by_cases h0 : c = 0
    · subst h0; simp at hb
    · omega
  rw [vp_mul hp ha hc]
  omega

theorem vp_pow {p a k : Nat} (hp : IsPrime p) (ha : a ≥ 1) :
    vp p (a ^ k) = k * vp p a := by
  induction k with
  | zero => simp [vp_one hp.1]
  | succ k ih =>
    rw [Nat.pow_succ, vp_mul hp (Nat.pow_pos ha) ha, ih, Nat.succ_mul]

theorem vp_prime_self {p : Nat} (hp : IsPrime p) : vp p p = 1 := by
  have hp2 : p ≥ 2 := hp.1
  rw [vp_eq_iff hp2 (by omega)]
  refine ⟨by rw [Nat.pow_one]; exact Nat.dvd_refl p, ?_⟩
  rw [Nat.pow_succ, Nat.pow_one]
  intro h
  have hle := Nat.le_of_dvd (by omega) h
  have hlt : p < p * p := by
    calc p = p * 1 := (Nat.mul_one p).symm
      _ < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

theorem vp_prime_other {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    vp p q = 0 := by
  have hp2 : p ≥ 2 := hp.1
  have hq2 : q ≥ 2 := hq.1
  rw [vp_eq_iff hp2 (by omega)]
  refine ⟨Nat.one_dvd q, ?_⟩
  simp only [Nat.zero_add, Nat.pow_one]
  intro h
  rcases hq.2 p h with h1 | h2
  · omega
  · exact hne h2

theorem vp_div_of_dvd {p a b : Nat} (hp : IsPrime p) (ha : a ≥ 1) (hb : b ≥ 1) (hdvd : a ∣ b) :
    vp p (b / a) = vp p b - vp p a := by
  have hba_pos : b / a ≥ 1 := nat_div_pos (Nat.le_of_dvd hb hdvd) ha
  have hmul : a * (b / a) = b := Nat.mul_div_cancel' hdvd
  have := vp_mul hp ha hba_pos
  rw [hmul] at this
  omega

theorem dvd_of_forall_prime_vp_le {a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1)
    (hall : ∀ p, IsPrime p → vp p a ≤ vp p b) : a ∣ b := by
  refine nat_strong_ind
    (P := fun x => ∀ y, x ≥ 1 → y ≥ 1 → (∀ p, IsPrime p → vp p x ≤ vp p y) → x ∣ y)
    ?_ a b ha hb hall
  intro x ih y hx hy hallxy
  by_cases hx1 : x = 1
  · subst hx1; exact Nat.one_dvd y
  · have hx2 : x ≥ 2 := by omega
    rcases exists_prime_dvd hx2 with ⟨p, hpp, hpx⟩
    have hp2 : p ≥ 2 := hpp.1
    have hvpx : vp p x ≥ 1 := vp_ge_of_pow_dvd hp2 hx (by simpa using hpx)
    have hvpy : vp p y ≥ 1 := Nat.le_trans hvpx (hallxy p hpp)
    have hpy : p ∣ y := Nat.dvd_trans (by simpa using Nat.pow_dvd_pow p hvpy) (pow_vp_dvd hp2 hy)
    have hxp_pos : x / p ≥ 1 := nat_div_pos (Nat.le_of_dvd hx hpx) (by omega)
    have hyp_pos : y / p ≥ 1 := nat_div_pos (Nat.le_of_dvd hy hpy) (by omega)
    have hxp_lt : x / p < x := Nat.div_lt_self hx (by omega)
    have hdvd_sub : x / p ∣ y / p := by
      apply ih (x / p) hxp_lt (y / p) hxp_pos hyp_pos
      intro q hqq
      rw [vp_div_of_dvd hqq (by omega) hx hpx, vp_div_of_dvd hqq (by omega) hy hpy]
      have := hallxy q hqq
      omega
    rw [← Nat.mul_div_cancel' hpx, ← Nat.mul_div_cancel' hpy]
    exact Nat.mul_dvd_mul_left p hdvd_sub

theorem eq_of_forall_prime_vp_eq {a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1)
    (hall : ∀ p, IsPrime p → vp p a = vp p b) : a = b := by
  have h1 : a ∣ b := dvd_of_forall_prime_vp_le ha hb (fun p hp => Nat.le_of_eq (hall p hp))
  have h2 : b ∣ a := dvd_of_forall_prime_vp_le hb ha (fun p hp => Nat.le_of_eq (hall p hp).symm)
  exact Nat.dvd_antisymm h1 h2

/-! ## Section 4: Exact Residue-Class Exclusion for Minimal-Smooth-LCM -/

/-- Exact residue-class exclusion: `∀ i ∈ {1..k}, ¬(Q ∣ m + i) ↔ m % Q < Q - k` whenever `k < Q`. -/
theorem minimal_smooth_mod_iff {m k Q : Nat} (hkQ : k < Q) :
    (∀ i, 1 ≤ i → i ≤ k → ¬ (Q ∣ m + i)) ↔ m % Q < Q - k := by
  have hQpos : 0 < Q := by omega
  constructor
  · intro hall
    apply Classical.byContradiction
    intro hge
    have hr : Q - k ≤ m % Q := by omega
    have hrlt : m % Q < Q := Nat.mod_lt m hQpos
    let i := Q - m % Q
    have hi1 : 1 ≤ i := by omega
    have hik : i ≤ k := by omega
    apply hall i hi1 hik
    have hdiv := Nat.div_add_mod m Q
    have hsum : m + i = Q * (m / Q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact ⟨m / Q + 1, hsum⟩
  · intro hlt i hi1 hik hdvd
    have hmod0 : (m + i) % Q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hdiv := Nat.div_add_mod m Q
    have hlt' : m % Q + i < Q := by omega
    have hmod_eq : (m + i) % Q = m % Q + i := by
      have : m + i = (m % Q + i) + Q * (m / Q) := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
    omega

/-- When `k + 1 = Q`, minimal-smoothness forces the unique residue `m ≡ 0 (mod Q)`. -/
theorem unique_residue_when_k_eq_pred_pow {m k Q : Nat} (hkQ : k + 1 = Q)
    (h : ∀ i, 1 ≤ i → i ≤ k → ¬ (Q ∣ m + i)) : Q ∣ m := by
  have hlt : m % Q < Q - k := (minimal_smooth_mod_iff (by omega)).mp h
  have h0 : m % Q = 0 := by omega
  exact Nat.dvd_of_mod_eq_zero h0

/-! ## Section 5: Counting Multiples in Consecutive Blocks and Legendre's Formula -/

def countMult (q m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countMult q m k + if q ∣ m + (k + 1) then 1 else 0

theorem countMult_eq_sub_div (q m k : Nat) (hq : q ≥ 1) :
    countMult q m k = (m + k) / q - m / q := by
  induction k with
  | zero => simp [countMult]
  | succ k ih =>
    unfold countMult
    rw [ih]
    have hstep : (m + (k + 1)) / q = (m + k) / q + if q ∣ m + (k + 1) then 1 else 0 := by
      by_cases hdvd : q ∣ m + (k + 1)
      · simp only [hdvd, ↓reduceIte]
        rcases hdvd with ⟨t, ht⟩
        have htpos : t ≥ 1 := by
          by_cases h0 : t = 0
          · subst h0; simp at ht
          · omega
        have h1 : (m + (k + 1)) / q = t := by
          rw [ht, Nat.mul_div_cancel_left t hq]
        have h2 : (m + k) / q = t - 1 := by
          have hqt : q * t = q * (t - 1) + q := by
            have : (t - 1) + 1 = t := Nat.sub_add_cancel htpos
            calc q * t = q * ((t - 1) + 1) := by rw [this]
              _ = q * (t - 1) + q := by rw [Nat.mul_add, Nat.mul_one]
          have heq : m + k = (q - 1) + q * (t - 1) := by omega
          rw [heq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega : q - 1 < q), Nat.zero_add]
        omega
      · simp only [hdvd, ↓reduceIte, Nat.add_zero]
        have hmod : (m + (k + 1)) % q ≥ 1 := by
          by_cases h0 : (m + (k + 1)) % q = 0
          · exact absurd (Nat.dvd_of_mod_eq_zero h0) hdvd
          · omega
        have h1 := Nat.div_add_mod (m + (k + 1)) q
        have hlt : (m + (k + 1)) % q - 1 < q := by
          have := Nat.mod_lt (m + (k + 1)) hq; omega
        have heq : m + k = ((m + (k + 1)) % q - 1) + q * ((m + (k + 1)) / q) := by omega
        rw [heq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hmono : m / q ≤ (m + k) / q := nat_div_le_div_right (by omega)
    omega

theorem countMult_le_ceil_div (q m k : Nat) (hq : q ≥ 1) :
    countMult q m k ≤ (k + q - 1) / q := by
  rw [countMult_eq_sub_div q m k hq]
  have hle : (m + k) / q ≤ m / q + (k + q - 1) / q := by
    have h1 := Nat.div_add_mod m q
    have h3 := Nat.div_add_mod (m + k) q
    have h4 := Nat.div_add_mod (k + q - 1) q
    have hm : m % q < q := Nat.mod_lt m hq
    have hkq : (k + q - 1) % q < q := Nat.mod_lt (k + q - 1) hq
    have hmul : q * ((m + k) / q) ≤ q * (m / q + (k + q - 1) / q) + (q - 1) := by
      rw [Nat.mul_add]
      omega
    apply Classical.byContradiction
    intro hgt
    have hge : m / q + (k + q - 1) / q + 1 ≤ (m + k) / q := by omega
    have hmul2 : q * (m / q + (k + q - 1) / q + 1) ≤ q * ((m + k) / q) :=
      Nat.mul_le_mul_left q hge
    rw [Nat.mul_add, Nat.mul_one] at hmul2
    omega
  rw [Nat.add_comm (m / q)] at hle
  exact Nat.sub_le_of_le_add hle

theorem countMult_ge_div (q m k : Nat) (hq : q ≥ 1) :
    k / q ≤ countMult q m k := by
  rw [countMult_eq_sub_div q m k hq]
  have h1 := Nat.div_add_mod m q
  have h2 := Nat.div_add_mod k q
  have h3 := Nat.div_add_mod (m + k) q
  have hmk : (m + k) % q < q := Nat.mod_lt (m + k) hq
  have hle : m / q + k / q ≤ (m + k) / q := by
    apply Classical.byContradiction
    intro hgt
    have hge : (m + k) / q + 1 ≤ m / q + k / q := by omega
    have hmul : q * ((m + k) / q + 1) ≤ q * (m / q + k / q) := Nat.mul_le_mul_left q hge
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add] at hmul
    omega
  omega

theorem countMult_zero (q k : Nat) (hq : q ≥ 1) : countMult q 0 k = k / q := by
  rw [countMult_eq_sub_div q 0 k hq]
  simp

/-! ## Section 6: Products, Factorials, Smooth/Rough Parts, and LCM -/

def blockProd (m : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => blockProd m k * (m + (k + 1))

def fact (k : Nat) : Nat := blockProd 0 k

theorem blockProd_pos (m k : Nat) : blockProd m k ≥ 1 := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    unfold blockProd
    exact Nat.mul_pos ih (by omega)

theorem fact_pos (k : Nat) : fact k ≥ 1 := blockProd_pos 0 k

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f (n + 1)

theorem sumRange_le {f g : Nat → Nat} (n : Nat) (h : ∀ r, 1 ≤ r → r ≤ n → f r ≤ g r) :
    sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    unfold sumRange
    exact Nat.add_le_add (ih (fun r h1 h2 => h r h1 (by omega))) (h (n + 1) (by omega) (Nat.le_refl _))

theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun r => f r + g r) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumRange
    rw [ih]
    omega

theorem sumRange_zero_fn (n : Nat) : sumRange (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold sumRange; rw [ih]

theorem sumRange_mono (f : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    sumRange f a ≤ sumRange f b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]; exact Nat.le_refl 0
  | succ b ih =>
    by_cases hlt : a ≤ b
    · change sumRange f a ≤ sumRange f b + f (b + 1)
      have := ih hlt
      omega
    · have ha : a = b + 1 := by omega
      rw [ha]; exact Nat.le_refl _

theorem vp_eq_sumRange_indicator {p x R : Nat} (hp : p ≥ 2) (hx : x ≥ 1)
    (hbound : vp p x ≤ R) :
    vp p x = sumRange (fun r => if p ^ r ∣ x then 1 else 0) R := by
  induction R with
  | zero =>
    unfold sumRange; omega
  | succ R ih =>
    unfold sumRange
    by_cases hle : vp p x ≤ R
    · have hndvd : ¬ (p ^ (R + 1) ∣ x) := by
        intro h
        have := vp_ge_of_pow_dvd hp hx h
        omega
      simp only [hndvd, ↓reduceIte, Nat.add_zero]
      exact ih hle
    · have heq : vp p x = R + 1 := by omega
      have hdvd : p ^ (R + 1) ∣ x := by rw [← heq]; exact pow_vp_dvd hp hx
      simp only [hdvd, ↓reduceIte]
      have hall : ∀ r, 1 ≤ r → r ≤ R → (if p ^ r ∣ x then 1 else 0) = 1 := by
        intro r _ hr
        have : p ^ r ∣ x := Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
        simp [this]
      have hsum : sumRange (fun r => if p ^ r ∣ x then 1 else 0) R = R := by
        clear ih hdvd hle heq hbound
        induction R with
        | zero => rfl
        | succ t iht =>
          unfold sumRange
          rw [iht (fun r h1 h2 => hall r h1 (by omega)), hall (t + 1) (by omega) (Nat.le_refl _)]
      rw [hsum, heq]

theorem vp_blockProd_eq_sumRange_countMult {p m k R : Nat} (hp : IsPrime p)
    (hbound : ∀ i, 1 ≤ i → i ≤ k → vp p (m + i) ≤ R) :
    vp p (blockProd m k) = sumRange (fun r => countMult (p ^ r) m k) R := by
  induction k with
  | zero =>
    simp only [blockProd, vp_one hp.1, countMult]
    exact (sumRange_zero_fn R).symm
  | succ k ih =>
    unfold blockProd
    rw [vp_mul hp (blockProd_pos m k) (by omega)]
    rw [ih (fun i h1 h2 => hbound i h1 (by omega))]
    rw [vp_eq_sumRange_indicator hp.1 (by omega) (hbound (k + 1) (by omega) (Nat.le_refl _))]
    rw [← sumRange_add]
    rfl

theorem vp_le_ep_of_le {p x k : Nat} (hp : p ≥ 2) (hx : x ≥ 1) (hxk : x ≤ k) :
    vp p x ≤ ep p k := by
  have hk1 : k ≥ 1 := by omega
  have hlt := lt_pow_ep_succ hp hk1
  have hndvd : ¬ (p ^ (ep p k + 1) ∣ x) := by
    intro h
    have := Nat.le_of_dvd hx h
    omega
  have := vp_lt_of_not_pow_dvd hp hx hndvd
  omega

/-- Legendre's formula: `vp p (k!) = ∑_{r=1}^{ep p k} ⌊k / p^r⌋`. -/
theorem vp_fact_eq_sumRange_div {p k : Nat} (hp : IsPrime p) (_hk : k ≥ 1) :
    vp p (fact k) = sumRange (fun r => k / p ^ r) (ep p k) := by
  unfold fact
  have hbound : ∀ i, 1 ≤ i → i ≤ k → vp p (0 + i) ≤ ep p k := by
    intro i hi1 hik
    rw [Nat.zero_add]
    exact vp_le_ep_of_le hp.1 hi1 hik
  rw [vp_blockProd_eq_sumRange_countMult hp hbound]
  have hcongr : ∀ R, sumRange (fun r => countMult (p ^ r) 0 k) R = sumRange (fun r => k / p ^ r) R := by
    intro R
    induction R with
    | zero => rfl
    | succ R ih =>
      unfold sumRange
      rw [ih, countMult_zero (p ^ (R + 1)) k (Nat.pow_pos (by have := hp.1; omega))]
  exact hcongr (ep p k)

/-- Smooth-rough factorization by stripping all prime factors ≤ k. -/
def stripUpTo : Nat → Nat → Nat
  | 0, x => x
  | b + 1, x =>
    let y := stripUpTo b x
    if isPrimeB (b + 1) then y / (b + 1) ^ vp (b + 1) y else y

def roughPart (k x : Nat) : Nat := stripUpTo k x
def smoothPart (k x : Nat) : Nat := x / roughPart k x

theorem stripUpTo_dvd (b x : Nat) (hx : x ≥ 1) : stripUpTo b x ∣ x ∧ stripUpTo b x ≥ 1 := by
  induction b with
  | zero => exact ⟨Nat.dvd_refl x, hx⟩
  | succ b ih =>
    unfold stripUpTo
    rcases ih with ⟨hdvd, hpos⟩
    by_cases hpb : isPrimeB (b + 1) = true
    · simp only [hpb, ↓reduceIte]
      have hp : IsPrime (b + 1) := (isPrimeB_eq_true_iff (b + 1)).mp hpb
      have hpow_dvd : (b + 1) ^ vp (b + 1) (stripUpTo b x) ∣ stripUpTo b x :=
        pow_vp_dvd hp.1 hpos
      have hpow_pos : (b + 1) ^ vp (b + 1) (stripUpTo b x) ≥ 1 := Nat.pow_pos (by have := hp.1; omega)
      have hdiv_dvd : stripUpTo b x / (b + 1) ^ vp (b + 1) (stripUpTo b x) ∣ stripUpTo b x :=
        ⟨(b + 1) ^ vp (b + 1) (stripUpTo b x), (Nat.div_mul_cancel hpow_dvd).symm⟩
      have hdiv_pos : stripUpTo b x / (b + 1) ^ vp (b + 1) (stripUpTo b x) ≥ 1 :=
        nat_div_pos (Nat.le_of_dvd hpos hpow_dvd) hpow_pos
      exact ⟨Nat.dvd_trans hdiv_dvd hdvd, hdiv_pos⟩
    · simp only [hpb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hdvd, hpos⟩

theorem roughPart_pos (k x : Nat) (hx : x ≥ 1) : roughPart k x ≥ 1 :=
  (stripUpTo_dvd k x hx).2

theorem roughPart_dvd (k x : Nat) (hx : x ≥ 1) : roughPart k x ∣ x :=
  (stripUpTo_dvd k x hx).1

theorem smoothPart_mul_roughPart {k x : Nat} (hx : x ≥ 1) :
    smoothPart k x * roughPart k x = x := by
  unfold smoothPart
  exact Nat.div_mul_cancel (roughPart_dvd k x hx)

theorem smoothPart_pos (k x : Nat) (hx : x ≥ 1) : smoothPart k x ≥ 1 := by
  unfold smoothPart
  exact nat_div_pos (Nat.le_of_dvd hx (roughPart_dvd k x hx)) (roughPart_pos k x hx)

theorem vp_stripUpTo (b x p : Nat) (hx : x ≥ 1) (hp : IsPrime p) :
    vp p (stripUpTo b x) = if p ≤ b then 0 else vp p x := by
  induction b with
  | zero =>
    unfold stripUpTo
    have : ¬ (p ≤ 0) := by have := hp.1; omega
    simp [this]
  | succ b ih =>
    unfold stripUpTo
    have hypos : stripUpTo b x ≥ 1 := (stripUpTo_dvd b x hx).2
    by_cases hpb : isPrimeB (b + 1) = true
    · simp only [hpb, ↓reduceIte]
      have hq : IsPrime (b + 1) := (isPrimeB_eq_true_iff (b + 1)).mp hpb
      have hpow_dvd : (b + 1) ^ vp (b + 1) (stripUpTo b x) ∣ stripUpTo b x :=
        pow_vp_dvd hq.1 hypos
      have hpow_pos : (b + 1) ^ vp (b + 1) (stripUpTo b x) ≥ 1 :=
        Nat.pow_pos (by have := hq.1; omega)
      rw [vp_div_of_dvd hp hpow_pos hypos hpow_dvd, vp_pow hp (by have := hq.1; omega)]
      by_cases heq : p = b + 1
      · subst heq
        rw [vp_prime_self hp, Nat.mul_one, Nat.sub_self]
        simp
      · rw [vp_prime_other hp hq heq, Nat.mul_zero, Nat.sub_zero, ih]
        by_cases hle : p ≤ b
        · have : p ≤ b + 1 := by omega
          simp [hle, this]
        · have : ¬ (p ≤ b + 1) := by omega
          simp [hle, this]
    · simp only [hpb, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      have hne : p ≠ b + 1 := by
        intro heq; subst heq
        exact hpb ((isPrimeB_eq_true_iff (b + 1)).mpr hp)
      by_cases hle : p ≤ b
      · have : p ≤ b + 1 := by omega
        simp [hle, this]
      · have : ¬ (p ≤ b + 1) := by omega
        simp [hle, this]

theorem vp_roughPart {k x p : Nat} (hx : x ≥ 1) (hp : IsPrime p) :
    vp p (roughPart k x) = if p ≤ k then 0 else vp p x :=
  vp_stripUpTo k x p hx hp

theorem vp_smoothPart {k x p : Nat} (hx : x ≥ 1) (hp : IsPrime p) :
    vp p (smoothPart k x) = if p ≤ k then vp p x else 0 := by
  have hmul := smoothPart_mul_roughPart (k := k) hx
  have hv := vp_mul hp (smoothPart_pos k x hx) (roughPart_pos k x hx)
  rw [hmul, vp_roughPart hx hp] at hv
  by_cases hpk : p ≤ k
  · simp only [hpk, ↓reduceIte] at hv ⊢; omega
  · simp only [hpk, ↓reduceIte] at hv ⊢; omega

theorem coprime_smooth_rough {k a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1) :
    Nat.gcd (smoothPart k a) (roughPart k b) = 1 := by
  apply Classical.byContradiction
  intro hne
  have hgpos : Nat.gcd (smoothPart k a) (roughPart k b) ≥ 1 :=
    Nat.gcd_pos_of_pos_left _ (smoothPart_pos k a ha)
  have hg2 : Nat.gcd (smoothPart k a) (roughPart k b) ≥ 2 := by omega
  rcases exists_prime_dvd hg2 with ⟨p, hpp, hpg⟩
  have hpa : p ∣ smoothPart k a := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpb : p ∣ roughPart k b := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hva : vp p (smoothPart k a) ≥ 1 := vp_ge_of_pow_dvd hpp.1 (smoothPart_pos k a ha) (by simpa using hpa)
  have hvb : vp p (roughPart k b) ≥ 1 := vp_ge_of_pow_dvd hpp.1 (roughPart_pos k b hb) (by simpa using hpb)
  rw [vp_smoothPart ha hpp] at hva
  rw [vp_roughPart hb hpp] at hvb
  by_cases hpk : p ≤ k
  · simp [hpk] at hvb
  · simp [hpk] at hva

def blockSmoothProd (m k : Nat) : Nat := smoothPart k (blockProd m k)
def blockRoughProd (m k : Nat) : Nat := roughPart k (blockProd m k)

theorem blockSmoothProd_eq_prod (m k : Nat) :
    blockSmoothProd m k * blockRoughProd m k = blockProd m k :=
  smoothPart_mul_roughPart (blockProd_pos m k)

/-! ## Section 7: Block LCM `Lk` and `Lk0` -/

def Lk (m : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.lcm (Lk m k) (m + (k + 1))

def Lk0 (k : Nat) : Nat := Lk 0 k

theorem Lk_pos (m k : Nat) : Lk m k ≥ 1 := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    unfold Lk
    have hmul : Lk m k * (m + (k + 1)) > 0 := Nat.mul_pos ih (by omega)
    have hgcd_dvd : Nat.gcd (Lk m k) (m + (k + 1)) ∣ Lk m k * (m + (k + 1)) :=
      Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right _ _)
    have hgcd_pos : Nat.gcd (Lk m k) (m + (k + 1)) > 0 := Nat.gcd_pos_of_pos_left _ ih
    exact nat_div_pos (Nat.le_of_dvd hmul hgcd_dvd) hgcd_pos

theorem Lk0_pos (k : Nat) : Lk0 k ≥ 1 := Lk_pos 0 k

theorem dvd_Lk {m k i : Nat} (hi1 : 1 ≤ i) (hik : i ≤ k) : m + i ∣ Lk m k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold Lk
    by_cases heq : i = k + 1
    · subst heq; exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem k_dvd_Lk0 {k : Nat} (hk : k ≥ 1) : k ∣ Lk0 k := by
  have := dvd_Lk (m := 0) (k := k) (i := k) hk (Nat.le_refl k)
  simpa [Lk0] using this

theorem vp_lcm {p a b : Nat} (hp : IsPrime p) (ha : a ≥ 1) (hb : b ≥ 1) :
    vp p (Nat.lcm a b) = max (vp p a) (vp p b) := by
  have hab : Nat.lcm a b ≥ 1 := by
    have hmul : a * b > 0 := Nat.mul_pos ha hb
    have hgd : Nat.gcd a b ∣ a * b := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right _ _)
    exact nat_div_pos (Nat.le_of_dvd hmul hgd) (Nat.gcd_pos_of_pos_left _ ha)
  have hge1 : vp p a ≤ vp p (Nat.lcm a b) := vp_le_of_dvd hp ha hab (Nat.dvd_lcm_left a b)
  have hge2 : vp p b ≤ vp p (Nat.lcm a b) := vp_le_of_dvd hp hb hab (Nat.dvd_lcm_right a b)
  have hge : max (vp p a) (vp p b) ≤ vp p (Nat.lcm a b) := Nat.max_le.mpr ⟨hge1, hge2⟩
  have hle : vp p (Nat.lcm a b) ≤ max (vp p a) (vp p b) := by
    have hgcd_pos : Nat.gcd a b ≥ 1 := Nat.gcd_pos_of_pos_left _ ha
    have hprod : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
    have hvprod : vp p (Nat.gcd a b) + vp p (Nat.lcm a b) = vp p a + vp p b := by
      rw [← vp_mul hp hgcd_pos hab, hprod, vp_mul hp ha hb]
    have hmin_dvd_a : p ^ min (vp p a) (vp p b) ∣ a :=
      Nat.dvd_trans (Nat.pow_dvd_pow p (Nat.min_le_left _ _)) (pow_vp_dvd hp.1 ha)
    have hmin_dvd_b : p ^ min (vp p a) (vp p b) ∣ b :=
      Nat.dvd_trans (Nat.pow_dvd_pow p (Nat.min_le_right _ _)) (pow_vp_dvd hp.1 hb)
    have hmin_dvd_g : p ^ min (vp p a) (vp p b) ∣ Nat.gcd a b :=
      Nat.dvd_gcd hmin_dvd_a hmin_dvd_b
    have hvmin : min (vp p a) (vp p b) ≤ vp p (Nat.gcd a b) :=
      vp_ge_of_pow_dvd hp.1 hgcd_pos hmin_dvd_g
    omega
  exact Nat.le_antisymm hle hge

theorem vp_Lk_le_iff {p m k r : Nat} (hp : IsPrime p) :
    vp p (Lk m k) ≤ r ↔ ∀ i, 1 ≤ i → i ≤ k → vp p (m + i) ≤ r := by
  induction k with
  | zero =>
    simp only [Lk, vp_one hp.1]
    constructor
    · intro _ i h1 h2; omega
    · intro _; exact Nat.zero_le r
  | succ k ih =>
    unfold Lk
    rw [vp_lcm hp (Lk_pos m k) (by omega), Nat.max_le, ih]
    constructor
    · intro ⟨h1, h2⟩ i hi1 hik
      by_cases heq : i = k + 1
      · subst heq; exact h2
      · exact h1 i hi1 (by omega)
    · intro hall
      exact ⟨fun i h1 h2 => hall i h1 (by omega), hall (k + 1) (by omega) (Nat.le_refl _)⟩

theorem vp_Lk0_eq_ep {p k : Nat} (hp : IsPrime p) (hpk : p ≤ k) :
    vp p (Lk0 k) = ep p k := by
  have hk1 : k ≥ 1 := by have := hp.1; omega
  have hle : vp p (Lk0 k) ≤ ep p k := by
    unfold Lk0
    rw [vp_Lk_le_iff hp]
    intro i hi1 hik
    rw [Nat.zero_add]
    exact vp_le_ep_of_le hp.1 hi1 hik
  have hge : ep p k ≤ vp p (Lk0 k) := by
    have hpow_le : p ^ ep p k ≤ k := pow_ep_le hp.1 hk1
    have hpow_pos : p ^ ep p k ≥ 1 := Nat.pow_pos (by have := hp.1; omega)
    have hdvd : p ^ ep p k ∣ Lk0 k := by
      have := dvd_Lk (m := 0) (k := k) (i := p ^ ep p k) hpow_pos hpow_le
      simpa [Lk0] using this
    exact vp_ge_of_pow_dvd hp.1 (Lk0_pos k) hdvd
  exact Nat.le_antisymm hle hge

theorem vp_Lk0_gt {p k : Nat} (hp : IsPrime p) (hgt : k < p) :
    vp p (Lk0 k) = 0 := by
  have hle : vp p (Lk0 k) ≤ 0 := by
    unfold Lk0
    rw [vp_Lk_le_iff hp]
    intro i hi1 hik
    have hndvd : ¬ (p ^ 1 ∣ 0 + i) := by
      simp only [Nat.pow_one, Nat.zero_add]
      intro h; have := Nat.le_of_dvd hi1 h; omega
    have := vp_lt_of_not_pow_dvd hp.1 (by omega) hndvd
    omega
  omega

/-! ## Section 8: Exact Smooth-Part Collapse (Zero `(m+k)^π(k)` Loss!) -/

/-- Minimal-smooth-LCM condition: no prime `p ≤ k` exceeds its minimal peak `e_p(k)` in `{m+1..m+k}`. -/
def MinimalSmoothLCM (m k : Nat) : Prop :=
  ∀ p, IsPrime p → p ≤ k → ∀ i, 1 ≤ i → i ≤ k → ¬ (p ^ (ep p k + 1) ∣ m + i)

/-- Individual smooth ceiling: `S_k(m+i) ∣ L_k(0)` for all `1 ≤ i ≤ k`. -/
theorem Sk_dvd_Lk0 {m k i : Nat} (hms : MinimalSmoothLCM m k) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    smoothPart k (m + i) ∣ Lk0 k := by
  apply dvd_of_forall_prime_vp_le (smoothPart_pos k (m + i) (by omega)) (Lk0_pos k)
  intro p hp
  rw [vp_smoothPart (by omega) hp]
  by_cases hpk : p ≤ k
  · simp only [hpk, ↓reduceIte]
    rw [vp_Lk0_eq_ep hp hpk]
    have hndvd := hms p hp hpk i hi1 hik
    have := vp_lt_of_not_pow_dvd hp.1 (by omega) hndvd
    omega
  · simp only [hpk, ↓reduceIte]
    exact Nat.zero_le _

theorem Sk_le_Lk0 {m k i : Nat} (hms : MinimalSmoothLCM m k) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    smoothPart k (m + i) ≤ Lk0 k :=
  Nat.le_of_dvd (Lk0_pos k) (Sk_dvd_Lk0 hms hi1 hik)

/-- Exact identity: `∑_{r=1}^{e_p(k)} ⌈k / p^r⌉ = v_p(k!) + e_p(k) - v_p(k)`. -/
theorem ceil_div_sum_identity {p k : Nat} (hp : IsPrime p) (hpk : p ≤ k) :
    sumRange (fun r => (k + p ^ r - 1) / p ^ r) (ep p k) =
      vp p (fact k) + ep p k - vp p k := by
  have hk1 : k ≥ 1 := by have := hp.1; omega
  have hvpk_le : vp p k ≤ ep p k := vp_le_ep_of_le hp.1 hk1 (Nat.le_refl k)
  rw [vp_fact_eq_sumRange_div hp hk1]
  have hterm : ∀ r, 1 ≤ r → r ≤ ep p k →
      (k + p ^ r - 1) / p ^ r = k / p ^ r + if r ≤ vp p k then 0 else 1 := by
    intro r hr1 _
    have hq : p ^ r ≥ 1 := Nat.pow_pos (by have := hp.1; omega)
    by_cases hle : r ≤ vp p k
    · simp only [hle, ↓reduceIte, Nat.add_zero]
      have hdvd : p ^ r ∣ k := Nat.dvd_trans (Nat.pow_dvd_pow p hle) (pow_vp_dvd hp.1 hk1)
      rcases hdvd with ⟨t, ht⟩
      have h1 : k / p ^ r = t := by rw [ht, Nat.mul_div_cancel_left t hq]
      have h2 : k + p ^ r - 1 = (p ^ r - 1) + p ^ r * t := by omega
      rw [h1, h2, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega : p ^ r - 1 < p ^ r), Nat.zero_add]
    · simp only [hle, ↓reduceIte]
      have hndvd : ¬ (p ^ r ∣ k) := by
        intro h; have := vp_ge_of_pow_dvd hp.1 hk1 h; omega
      have hmod_pos : k % p ^ r ≥ 1 := by
        by_cases h0 : k % p ^ r = 0
        · exact absurd (Nat.dvd_of_mod_eq_zero h0) hndvd
        · omega
      have hdiv := Nat.div_add_mod k (p ^ r)
      have hlt : k % p ^ r - 1 < p ^ r := by
        have := Nat.mod_lt k hq; omega
      have heq : k + p ^ r - 1 = (k % p ^ r - 1) + p ^ r * (k / p ^ r + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [heq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hsum_eq :
      sumRange (fun r => (k + p ^ r - 1) / p ^ r) (ep p k) =
      sumRange (fun r => k / p ^ r + if r ≤ vp p k then 0 else 1) (ep p k) := by
    have gen : ∀ n, n ≤ ep p k →
        sumRange (fun r => (k + p ^ r - 1) / p ^ r) n =
        sumRange (fun r => k / p ^ r + if r ≤ vp p k then 0 else 1) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        unfold sumRange
        rw [ih (by omega), hterm (n + 1) (by omega) hn]
    exact gen (ep p k) (Nat.le_refl _)
  rw [hsum_eq, sumRange_add]
  have htail : ∀ e v, sumRange (fun r => if r ≤ v then 0 else 1) e = e - v := by
    intro e v
    induction e with
    | zero => unfold sumRange; omega
    | succ e ih =>
      unfold sumRange
      rw [ih]
      by_cases hle : e + 1 ≤ v
      · simp only [hle, ↓reduceIte, Nat.add_zero]; omega
      · simp only [hle, ↓reduceIte]; omega
  rw [htail (ep p k) (vp p k)]
  omega

/-- **EXACT FINITE-k SMOOTH-PART CEILING (ZERO `(m+k)^π(k)` LOSS!)**:
    For every `k ≥ 1` and minimal-smooth-LCM block `m`:
      `∏_{i=1}^k S_k(m+i) ∣ k! * (L_k(0) / k)`. -/
theorem prod_Sk_dvd_factorial_mul_Lk0_div_k {m k : Nat} (hk : k ≥ 1)
    (hms : MinimalSmoothLCM m k) :
    blockSmoothProd m k ∣ fact k * (Lk0 k / k) := by
  have hkdvd : k ∣ Lk0 k := k_dvd_Lk0 hk
  have hLk0_div_pos : Lk0 k / k ≥ 1 := nat_div_pos (Nat.le_of_dvd (Lk0_pos k) hkdvd) hk
  have hrhs_pos : fact k * (Lk0 k / k) ≥ 1 := Nat.mul_pos (fact_pos k) hLk0_div_pos
  unfold blockSmoothProd
  apply dvd_of_forall_prime_vp_le (smoothPart_pos k (blockProd m k) (blockProd_pos m k)) hrhs_pos
  intro p hp
  rw [vp_smoothPart (blockProd_pos m k) hp]
  by_cases hpk : p ≤ k
  · simp only [hpk, ↓reduceIte]
    have hbound : ∀ i, 1 ≤ i → i ≤ k → vp p (m + i) ≤ ep p k := by
      intro i hi1 hik
      have := vp_lt_of_not_pow_dvd hp.1 (by omega) (hms p hp hpk i hi1 hik)
      omega
    rw [vp_blockProd_eq_sumRange_countMult hp hbound]
    have hle_ceil : sumRange (fun r => countMult (p ^ r) m k) (ep p k) ≤
        sumRange (fun r => (k + p ^ r - 1) / p ^ r) (ep p k) := by
      apply sumRange_le
      intro r _ _
      exact countMult_le_ceil_div (p ^ r) m k (Nat.pow_pos (by have := hp.1; omega))
    rw [ceil_div_sum_identity hp hpk] at hle_ceil
    rw [vp_mul hp (fact_pos k) hLk0_div_pos, vp_div_of_dvd hp hk (Lk0_pos k) hkdvd, vp_Lk0_eq_ep hp hpk]
    have hvpk_le : vp p k ≤ ep p k := vp_le_ep_of_le hp.1 hk (Nat.le_refl k)
    omega
  · simp only [hpk, ↓reduceIte]
    exact Nat.zero_le _

/-- Universal lower bound: `k! ∣ ∏_{i=1}^k S_k(n+i)` for all `n` and `k ≥ 1`. -/
theorem factorial_dvd_blockSmoothProd (n k : Nat) (hk : k ≥ 1) :
    fact k ∣ blockSmoothProd n k := by
  unfold blockSmoothProd
  apply dvd_of_forall_prime_vp_le (fact_pos k) (smoothPart_pos k (blockProd n k) (blockProd_pos n k))
  intro p hp
  rw [vp_smoothPart (blockProd_pos n k) hp]
  by_cases hpk : p ≤ k
  · simp only [hpk, ↓reduceIte]
    rw [vp_fact_eq_sumRange_div hp hk]
    let R := max (ep p k) (n + k)
    have hbound : ∀ i, 1 ≤ i → i ≤ k → vp p (n + i) ≤ R := by
      intro i _ hik
      have hvp_le : vp p (n + i) ≤ n + i := by
        have hpow : p ^ vp p (n + i) ≤ n + i := Nat.le_of_dvd (by omega) (pow_vp_dvd hp.1 (by omega))
        have hge : vp p (n + i) < p ^ vp p (n + i) := by
          have : ∀ t, t < 2 ^ t := by
            intro t; induction t with
            | zero => simp
            | succ t iht => rw [Nat.pow_succ]; omega
          have hpow_mono : 2 ^ vp p (n + i) ≤ p ^ vp p (n + i) := Nat.pow_le_pow_left hp.1 _
          exact Nat.lt_of_lt_of_le (this _) hpow_mono
        omega
      have : n + i ≤ n + k := by omega
      have : n + k ≤ R := Nat.le_max_right _ _
      omega
    rw [vp_blockProd_eq_sumRange_countMult hp hbound]
    have h1 : sumRange (fun r => k / p ^ r) (ep p k) ≤
        sumRange (fun r => countMult (p ^ r) n k) (ep p k) := by
      apply sumRange_le
      intro r _ _
      exact countMult_ge_div (p ^ r) n k (Nat.pow_pos (by have := hp.1; omega))
    exact Nat.le_trans h1 (sumRange_mono _ (Nat.le_max_left _ _))
  · simp only [hpk, ↓reduceIte]
    have hnot : ¬ (p ∣ fact k) := by
      unfold fact
      have gen : ∀ t, t ≤ k → ¬ (p ∣ blockProd 0 t) := by
        intro t ht
        induction t with
        | zero =>
          simp only [blockProd]; intro h; have := Nat.le_of_dvd (by omega) h; have := hp.1; omega
        | succ t ih =>
          unfold blockProd
          intro h
          rcases hp.dvd_mul h with h1 | h2
          · exact ih (by omega) h1
          · have := Nat.le_of_dvd (by omega) h2; omega
      exact gen k (Nat.le_refl k)
    have hlt := vp_lt_of_not_pow_dvd (r := 1) hp.1 (fact_pos k) (by rw [Nat.pow_one]; exact hnot)
    omega

/-! ## Section 9: Rough-Part Equality and Exact Block-Ratio Bound -/

/-- For any prime `p > k`, `p` divides at most one element of `{m+1..m+k}`, so `vp p (blockProd m k) = vp p (Lk m k)`. -/
theorem vp_blockProd_eq_vp_Lk_of_prime_gt {p m k : Nat} (hp : IsPrime p) (hgt : k < p) :
    vp p (blockProd m k) = vp p (Lk m k) := by
  induction k with
  | zero => simp [blockProd, Lk]
  | succ k ih =>
    unfold blockProd Lk
    rw [vp_mul hp (blockProd_pos m k) (by omega), vp_lcm hp (Lk_pos m k) (by omega)]
    rw [ih (by omega)]
    by_cases hdvd : p ∣ m + (k + 1)
    · have hzero : vp p (Lk m k) = 0 := by
        have hle : vp p (Lk m k) ≤ 0 := by
          rw [vp_Lk_le_iff hp]
          intro i hi1 hik
          have hnd : ¬ (p ∣ m + i) := by
            intro hi
            have hdiff : p ∣ (m + (k + 1)) - (m + i) := nat_dvd_sub hdvd hi
            have hsub : (m + (k + 1)) - (m + i) = k + 1 - i := by omega
            rw [hsub] at hdiff
            have := Nat.le_of_dvd (by omega) hdiff
            omega
          have hlt := vp_lt_of_not_pow_dvd (r := 1) hp.1 (by omega : m + i ≥ 1) (by rw [Nat.pow_one]; exact hnd)
          omega
        omega
      rw [hzero, Nat.zero_add, Nat.max_eq_right (Nat.zero_le _)]
    · have hzero : vp p (m + (k + 1)) = 0 := by
        have hlt := vp_lt_of_not_pow_dvd (r := 1) hp.1 (by omega : m + (k + 1) ≥ 1) (by rw [Nat.pow_one]; exact hdvd)
        omega
      rw [hzero, Nat.add_zero, Nat.max_eq_left (Nat.zero_le _)]

theorem blockRoughProd_eq_of_Lk_eq {m n k : Nat} (hLk : Lk m k = Lk n k) :
    blockRoughProd m k = blockRoughProd n k := by
  unfold blockRoughProd
  apply eq_of_forall_prime_vp_eq (roughPart_pos k _ (blockProd_pos m k)) (roughPart_pos k _ (blockProd_pos n k))
  intro p hp
  rw [vp_roughPart (blockProd_pos m k) hp, vp_roughPart (blockProd_pos n k) hp]
  by_cases hpk : p ≤ k
  · simp [hpk]
  · simp only [hpk, ↓reduceIte]
    rw [vp_blockProd_eq_vp_Lk_of_prime_gt hp (by omega),
        vp_blockProd_eq_vp_Lk_of_prime_gt hp (by omega), hLk]

/-- Exact block-product ratio bound: `∏(m+i) * k ≤ ∏(n+i) * L_k(0)`. -/
theorem minimal_smooth_blockProd_ratio_bound {m n k : Nat} (hk : k ≥ 1)
    (hLk : Lk m k = Lk n k) (hms : MinimalSmoothLCM m k) :
    blockProd m k * k ≤ blockProd n k * Lk0 k := by
  have hrough : blockRoughProd m k = blockRoughProd n k := blockRoughProd_eq_of_Lk_eq hLk
  have h1 : blockSmoothProd m k ≤ fact k * (Lk0 k / k) :=
    Nat.le_of_dvd (Nat.mul_pos (fact_pos k) (nat_div_pos (Nat.le_of_dvd (Lk0_pos k) (k_dvd_Lk0 hk)) hk))
      (prod_Sk_dvd_factorial_mul_Lk0_div_k hk hms)
  have h2 : fact k ≤ blockSmoothProd n k :=
    Nat.le_of_dvd (smoothPart_pos k _ (blockProd_pos n k)) (factorial_dvd_blockSmoothProd n k hk)
  have hmul : blockSmoothProd m k * k ≤ blockSmoothProd n k * Lk0 k := by
    calc blockSmoothProd m k * k
        ≤ (fact k * (Lk0 k / k)) * k := Nat.mul_le_mul_right k h1
      _ = fact k * ((Lk0 k / k) * k) := Nat.mul_assoc _ _ _
      _ = fact k * Lk0 k := by rw [Nat.div_mul_cancel (k_dvd_Lk0 hk)]
      _ ≤ blockSmoothProd n k * Lk0 k := Nat.mul_le_mul_right (Lk0 k) h2
  calc blockProd m k * k
      = (blockSmoothProd m k * blockRoughProd m k) * k := by rw [blockSmoothProd_eq_prod]
    _ = (blockSmoothProd m k * k) * blockRoughProd m k := by rw [Nat.mul_right_comm]
    _ ≤ (blockSmoothProd n k * Lk0 k) * blockRoughProd m k := Nat.mul_le_mul_right _ hmul
    _ = (blockSmoothProd n k * blockRoughProd n k) * Lk0 k := by rw [hrough, Nat.mul_right_comm]
    _ = blockProd n k * Lk0 k := by rw [blockSmoothProd_eq_prod]

theorem blockProd_ratio_le_pow {m n k : Nat} (hmn : n ≤ m) :
    (m + k) ^ k * blockProd n k ≤ (n + k) ^ k * blockProd m k := by
  suffices h : ∀ t, t ≤ k → (m + k) ^ t * blockProd n t ≤ (n + k) ^ t * blockProd m t from
    h k (Nat.le_refl k)
  intro t ht
  induction t with
  | zero => simp [blockProd]
  | succ t ih =>
    unfold blockProd
    rw [Nat.pow_succ, Nat.pow_succ]
    have hstep : (m + k) * (n + (t + 1)) ≤ (n + k) * (m + (t + 1)) := by
      let s := t + 1
      have hsk : s ≤ k := ht
      have h1 : (m + k) * (n + s) = m * n + m * s + (k * n + k * s) := by
        rw [Nat.add_mul, Nat.mul_add m n s, Nat.mul_add k n s]
      have h2 : (n + k) * (m + s) = m * n + n * s + (k * m + k * s) := by
        rw [Nat.add_mul, Nat.mul_add n m s, Nat.mul_add k m s, Nat.mul_comm n m]
      have hdiff : (k - s) * n ≤ (k - s) * m := Nat.mul_le_mul_left _ hmn
      have hsub1 : (k - s) * n + s * n = k * n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hsk]
      have hsub2 : (k - s) * m + s * m = k * m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hsk]
      rw [Nat.mul_comm s n] at hsub1
      rw [Nat.mul_comm s m] at hsub2
      show (m + k) * (n + s) ≤ (n + k) * (m + s)
      omega
    have hih := ih (by omega)
    have hrearr1 : ((m + k) ^ t * (m + k)) * (blockProd n t * (n + (t + 1))) =
        ((m + k) ^ t * blockProd n t) * ((m + k) * (n + (t + 1))) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (m + k) (blockProd n t), ← Nat.mul_assoc, ← Nat.mul_assoc,
          Nat.mul_assoc ((m + k) ^ t * blockProd n t)]
    have hrearr2 : ((n + k) ^ t * (n + k)) * (blockProd m t * (m + (t + 1))) =
        ((n + k) ^ t * blockProd m t) * ((n + k) * (m + (t + 1))) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (n + k) (blockProd m t), ← Nat.mul_assoc, ← Nat.mul_assoc,
          Nat.mul_assoc ((n + k) ^ t * blockProd m t)]
    rw [hrearr1, hrearr2]
    exact Nat.mul_le_mul hih hstep

/-- **EXACT ZERO-LOSS BLOCK-RATIO BOUND:** `(m + k)^k * k ≤ (n + k)^k * L_k(0)`. -/
theorem minimal_smooth_ratio_bound {m n k : Nat} (hk : k ≥ 1) (hmn : n ≤ m)
    (hLk : Lk m k = Lk n k) (hms : MinimalSmoothLCM m k) :
    (m + k) ^ k * k ≤ (n + k) ^ k * Lk0 k := by
  have h1 := blockProd_ratio_le_pow (k := k) hmn
  have h2 := minimal_smooth_blockProd_ratio_bound hk hLk hms
  have hbn : blockProd n k ≥ 1 := blockProd_pos n k
  have hmul : ((m + k) ^ k * k) * blockProd n k ≤ ((n + k) ^ k * Lk0 k) * blockProd n k := by
    calc ((m + k) ^ k * k) * blockProd n k
        = ((m + k) ^ k * blockProd n k) * k := by rw [Nat.mul_right_comm]
      _ ≤ ((n + k) ^ k * blockProd m k) * k := Nat.mul_le_mul_right k h1
      _ = (n + k) ^ k * (blockProd m k * k) := Nat.mul_assoc _ _ _
      _ ≤ (n + k) ^ k * (blockProd n k * Lk0 k) := Nat.mul_le_mul_left _ h2
      _ = ((n + k) ^ k * Lk0 k) * blockProd n k := by
            rw [Nat.mul_comm (blockProd n k) (Lk0 k), ← Nat.mul_assoc]
  exact nat_le_of_mul_le_mul_right hmul hbn

/-! ## Section 10: Universal Divisibility `k! * (L_k(0)/k) ∣ S_k((2k-1)!)` -/

/-- Termwise inequality: for `1 ≤ q ≤ k`, `⌈k / q⌉ ≤ ⌊(2k - 1) / q⌋`. -/
theorem ceil_div_le_two_k_sub_one_div {k q : Nat} (hq : q ≥ 1) (hqk : q ≤ k) :
    (k + q - 1) / q ≤ (2 * k - 1) / q := by
  have hdiv := Nat.div_add_mod k q
  have hq_le_k_div : k / q ≥ 1 := nat_div_pos hqk hq
  by_cases hmod : k % q = 0
  · have hk_eq : k = q * (k / q) := by omega
    have h1 : (k + q - 1) / q = k / q := by
      have heq : k + q - 1 = (q - 1) + q * (k / q) := by omega
      rw [heq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega : q - 1 < q), Nat.zero_add]
    have h2 : (2 * k - 1) / q = 2 * (k / q) - 1 := by
      have hpos : 2 * (k / q) ≥ 2 := by omega
      have hqt : q * (2 * (k / q)) = q * (2 * (k / q) - 1) + q := by
        have hsub : (2 * (k / q) - 1) + 1 = 2 * (k / q) := Nat.sub_add_cancel (by omega)
        calc q * (2 * (k / q)) = q * ((2 * (k / q) - 1) + 1) := by rw [hsub]
          _ = q * (2 * (k / q) - 1) + q := by rw [Nat.mul_add, Nat.mul_one]
      have h2k : 2 * k = q * (2 * (k / q)) := by
        calc 2 * k = 2 * (q * (k / q)) := by rw [← hk_eq]
          _ = q * (2 * (k / q)) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc]
      have heq : 2 * k - 1 = (q - 1) + q * (2 * (k / q) - 1) := by omega
      rw [heq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega : q - 1 < q), Nat.zero_add]
    omega
  · have hmod_pos : k % q ≥ 1 := by omega
    have h1 : (k + q - 1) / q = k / q + 1 := by
      have hlt : k % q - 1 < q := by have := Nat.mod_lt k hq; omega
      have heq : k + q - 1 = (k % q - 1) + q * (k / q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [heq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hlt, Nat.zero_add]
    have h2 : 2 * (k / q) ≤ (2 * k - 1) / q := by
      have hle : q * (2 * (k / q)) ≤ 2 * k - 1 := by
        have : q * (2 * (k / q)) = 2 * (q * (k / q)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
        omega
      have hdiv_le := nat_div_le_div_right (c := q) hle
      rwa [Nat.mul_div_cancel_left _ hq] at hdiv_le
    omega

/-- **UNIVERSAL DIVISIBILITY THEOREM:** `k! * (L_k(0) / k) ∣ S_k((2k - 1)!)` for all `k ≥ 1`. -/
theorem factorial_mul_Lk0_div_k_dvd_Sk_two_k_sub_one_fact {k : Nat} (hk : k ≥ 1) :
    fact k * (Lk0 k / k) ∣ smoothPart k (fact (2 * k - 1)) := by
  have hkdvd : k ∣ Lk0 k := k_dvd_Lk0 hk
  have hLk0_div_pos : Lk0 k / k ≥ 1 := nat_div_pos (Nat.le_of_dvd (Lk0_pos k) hkdvd) hk
  have hlhs_pos : fact k * (Lk0 k / k) ≥ 1 := Nat.mul_pos (fact_pos k) hLk0_div_pos
  have hrhs_pos : smoothPart k (fact (2 * k - 1)) ≥ 1 := smoothPart_pos k _ (fact_pos (2 * k - 1))
  apply dvd_of_forall_prime_vp_le hlhs_pos hrhs_pos
  intro p hp
  rw [vp_smoothPart (fact_pos (2 * k - 1)) hp]
  by_cases hpk : p ≤ k
  · simp only [hpk, ↓reduceIte]
    rw [vp_mul hp (fact_pos k) hLk0_div_pos, vp_div_of_dvd hp hk (Lk0_pos k) hkdvd, vp_Lk0_eq_ep hp hpk]
    have hvpk_le : vp p k ≤ ep p k := vp_le_ep_of_le hp.1 hk (Nat.le_refl k)
    have hident := ceil_div_sum_identity hp hpk
    have hlhs_eq : vp p (fact k) + (ep p k - vp p k) =
        sumRange (fun r => (k + p ^ r - 1) / p ^ r) (ep p k) := by omega
    rw [hlhs_eq, vp_fact_eq_sumRange_div hp (by omega : 2 * k - 1 ≥ 1)]
    have hep_le : ep p k ≤ ep p (2 * k - 1) := by
      have hpow : p ^ ep p k ≤ 2 * k - 1 := by
        have := pow_ep_le hp.1 hk; omega
      have hlt := lt_pow_ep_succ hp.1 (by omega : 2 * k - 1 ≥ 1)
      apply Classical.byContradiction
      intro hgt
      have hge : ep p (2 * k - 1) + 1 ≤ ep p k := by omega
      have : p ^ (ep p (2 * k - 1) + 1) ≤ p ^ ep p k := Nat.pow_le_pow_right (by have := hp.1; omega) hge
      omega
    have hstep1 : sumRange (fun r => (k + p ^ r - 1) / p ^ r) (ep p k) ≤
        sumRange (fun r => (2 * k - 1) / p ^ r) (ep p k) := by
      apply sumRange_le
      intro r hr1 hre
      have hpr_le : p ^ r ≤ k :=
        Nat.le_trans (Nat.pow_le_pow_right (by have := hp.1; omega) hre) (pow_ep_le hp.1 hk)
      exact ceil_div_le_two_k_sub_one_div (Nat.pow_pos (by have := hp.1; omega)) hpr_le
    exact Nat.le_trans hstep1 (sumRange_mono _ hep_le)
  · simp only [hpk, ↓reduceIte]
    rw [vp_mul hp (fact_pos k) hLk0_div_pos, vp_div_of_dvd hp hk (Lk0_pos k) hkdvd, vp_Lk0_gt hp (by omega)]
    have hfact0 : vp p (fact k) = 0 := by
      have hnot : ¬ (p ∣ fact k) := by
        unfold fact
        have gen : ∀ t, t ≤ k → ¬ (p ∣ blockProd 0 t) := by
          intro t ht
          induction t with
          | zero =>
            simp only [blockProd]; intro h; have := Nat.le_of_dvd (by omega) h; have := hp.1; omega
          | succ t ih =>
            unfold blockProd
            intro h
            rcases hp.dvd_mul h with h1 | h2
            · exact ih (by omega) h1
            · have := Nat.le_of_dvd (by omega) h2; omega
        exact gen k (Nat.le_refl k)
      have hlt := vp_lt_of_not_pow_dvd hp.1 (fact_pos k) (by rw [Nat.pow_one]; exact hnot)
      omega
    omega

/-! ## Section 11: Shift-Window Divisibility and Zero-Loss Shift Lower Bound -/

/-- Shift-window product `∏_{t=-(k-1)}^{k-1} (D + t) = blockProd (D - k) (2*k - 1)` for `D ≥ k`. -/
def shiftWindowProd (D k : Nat) : Nat := blockProd (D - k) (2 * k - 1)

theorem factor_dvd_blockProd {m k i : Nat} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    m + i ∣ blockProd m k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold blockProd
    by_cases heq : i = k + 1
    · subst heq; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

/-- Every prime power `p^a ∣ P_big` (with `p > k`) divides some factor of `shiftWindowProd D k`. -/
theorem blockRoughProd_dvd_shiftWindowProd {m n k : Nat} (hk : k ≥ 1) (hmn : m ≥ n + k)
    (hLk : Lk m k = Lk n k) :
    blockRoughProd m k ∣ shiftWindowProd (m - n) k := by
  unfold blockRoughProd
  apply dvd_of_forall_prime_vp_le (roughPart_pos k _ (blockProd_pos m k)) (blockProd_pos (m - n - k) (2 * k - 1))
  intro p hp
  rw [vp_roughPart (blockProd_pos m k) hp]
  by_cases hpk : p ≤ k
  · simp [hpk]
  · simp only [hpk, ↓reduceIte]
    rw [vp_blockProd_eq_vp_Lk_of_prime_gt hp (by omega)]
    have hex_max : ∀ a, ∃ i, 1 ≤ i ∧ i ≤ k ∧ vp p (Lk a k) ≤ vp p (a + i) := by
      intro a
      apply Classical.byContradiction
      intro hall
      by_cases h0 : vp p (Lk a k) = 0
      · exact hall ⟨1, Nat.le_refl 1, hk, by omega⟩
      · have hle : vp p (Lk a k) ≤ vp p (Lk a k) - 1 := by
          rw [vp_Lk_le_iff hp]
          intro i hi1 hik
          apply Classical.byContradiction
          intro hgt
          exact hall ⟨i, hi1, hik, by omega⟩
        omega
    rcases hex_max m with ⟨i, hi1, hik, hvi⟩
    rcases hex_max n with ⟨j, hj1, hjk, hvj⟩
    rw [← hLk] at hvj
    let r := vp p (Lk m k)
    have hpm : p ^ r ∣ m + i := Nat.dvd_trans (Nat.pow_dvd_pow p hvi) (pow_vp_dvd hp.1 (by omega))
    have hpn : p ^ r ∣ n + j := Nat.dvd_trans (Nat.pow_dvd_pow p hvj) (pow_vp_dvd hp.1 (by omega))
    have hdiff : p ^ r ∣ (m + i) - (n + j) := nat_dvd_sub hpm hpn
    let idx := k + i - j
    have hidx1 : 1 ≤ idx := by omega
    have hidx2 : idx ≤ 2 * k - 1 := by omega
    have heq : (m + i) - (n + j) = (m - n - k) + idx := by omega
    rw [heq] at hdiff
    have hdvd_win : p ^ r ∣ shiftWindowProd (m - n) k :=
      Nat.dvd_trans hdiff (factor_dvd_blockProd hidx1 hidx2)
    exact vp_ge_of_pow_dvd hp.1 (blockProd_pos _ _) hdvd_win

/-- `S_k((2k - 1)!) ∣ shiftWindowProd D k`. -/
theorem Sk_two_k_sub_one_fact_dvd_shiftWindowProd (D k : Nat) (hk : k ≥ 1) :
    smoothPart k (fact (2 * k - 1)) ∣ shiftWindowProd D k := by
  have h1 : smoothPart k (fact (2 * k - 1)) ∣ fact (2 * k - 1) :=
    ⟨roughPart k (fact (2 * k - 1)), (smoothPart_mul_roughPart (fact_pos (2 * k - 1))).symm⟩
  have h2 : fact (2 * k - 1) ∣ blockSmoothProd (D - k) (2 * k - 1) :=
    factorial_dvd_blockSmoothProd (D - k) (2 * k - 1) (by omega)
  have h3 : blockSmoothProd (D - k) (2 * k - 1) ∣ shiftWindowProd D k :=
    ⟨blockRoughProd (D - k) (2 * k - 1), (blockSmoothProd_eq_prod (D - k) (2 * k - 1)).symm⟩
  exact Nat.dvd_trans h1 (Nat.dvd_trans h2 h3)

/-- **EXACT SHIFT-WINDOW DIVISIBILITY:** `P_big * S_k((2k - 1)!) ∣ ∏_{t=-(k-1)}^{k-1} (D + t)`. -/
theorem shift_window_dvd {m n k : Nat} (hk : k ≥ 1) (hmn : m ≥ n + k)
    (hLk : Lk m k = Lk n k) :
    blockRoughProd m k * smoothPart k (fact (2 * k - 1)) ∣ shiftWindowProd (m - n) k := by
  have h1 := blockRoughProd_dvd_shiftWindowProd hk hmn hLk
  have h2 := Sk_two_k_sub_one_fact_dvd_shiftWindowProd (m - n) k hk
  have hcop : Nat.gcd (blockRoughProd m k) (smoothPart k (fact (2 * k - 1))) = 1 := by
    rw [Nat.gcd_comm]
    exact coprime_smooth_rough (fact_pos (2 * k - 1)) (blockProd_pos m k)
  exact dvd_mul_of_coprime h1 h2 hcop

/-- Helper: `(D - s) * (D + s) < D * D` for `1 ≤ s < D`. -/
theorem diff_sq_lt {D s : Nat} (hs1 : 1 ≤ s) (hsD : s < D) : (D - s) * (D + s) < D * D := by
  have h1 : (D - s) * (D + s) + s * s = D * D := by
    rw [Nat.mul_add, nat_sub_mul, nat_sub_mul, Nat.mul_comm s D]
    have hds : s * s ≤ D * s := Nat.mul_le_mul_right s (by omega)
    have hdd : D * s ≤ D * D := Nat.mul_le_mul_left D (by omega)
    omega
  have hpos : s * s ≥ 1 := Nat.mul_pos hs1 hs1
  omega

/-- Helper: `shiftWindowProd D k < D^(2k - 1)` for all `k ≥ 2` and `D ≥ k`. -/
theorem shiftWindowProd_lt_pow {D k : Nat} (hk : k ≥ 2) (hDk : D ≥ k) :
    shiftWindowProd D k < D ^ (2 * k - 1) := by
  unfold shiftWindowProd
  have hpair : ∀ t, 1 ≤ t → t < D → blockProd (D - t - 1) (2 * t + 1) < D ^ (2 * t + 1) := by
    intro t ht1 htD
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0
        simp only [blockProd, Nat.one_mul, Nat.pow_succ, Nat.pow_zero]
        have h1 : (D - 1 - 1 + 1) = D - 1 := by omega
        have h2 : (D - 1 - 1 + 2) = D := by omega
        have h3 : (D - 1 - 1 + 3) = D + 1 := by omega
        rw [h1, h2, h3]
        have hsq : (D - 1) * (D + 1) < D * D := diff_sq_lt (by omega) (by omega)
        calc (D - 1) * D * (D + 1)
            = ((D - 1) * (D + 1)) * D := by rw [Nat.mul_right_comm]
          _ < (D * D) * D := Nat.mul_lt_mul_of_pos_right hsq (by omega)
          _ = D * D * D := rfl
      · have ht1' : 1 ≤ t := by omega
        have hih := ih ht1' (by omega)
        have hshift : ∀ a s, blockProd a (s + 1) = (a + 1) * blockProd (a + 1) s := by
          intro a s
          induction s with
          | zero => simp [blockProd]
          | succ s ihs =>
            unfold blockProd
            rw [ihs, Nat.mul_assoc]
            have : a + (s + 2) = a + 1 + (s + 1) := by omega
            rw [this]
        have heq1 : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
        rw [heq1]
        unfold blockProd
        rw [hshift (D - (t + 1) - 1) (2 * t + 1)]
        have ha1 : D - (t + 1) - 1 + 1 = D - t - 1 := by omega
        have ha2 : D - (t + 1) - 1 + (2 * t + 1 + 2) = D + (t + 1) := by omega
        rw [ha2]
        have hmid : (D - (t + 1) - 1 + 1) * blockProd (D - (t + 1) - 1 + 1) (2 * t + 1) * (D + (t + 1)) =
            blockProd (D - t - 1) (2 * t + 1) * ((D - (t + 1)) * (D + (t + 1))) := by
          rw [ha1]
          have : D - t - 1 = D - (t + 1) := by omega
          rw [Nat.mul_comm (D - t - 1), Nat.mul_assoc, this]
        rw [hmid]
        have hsq : (D - (t + 1)) * (D + (t + 1)) < D * D := diff_sq_lt (by omega) (by omega)
        have hpow_eq : D ^ (2 * t + 1 + 2) = D ^ (2 * t + 1) * (D * D) := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
        rw [hpow_eq]
        exact Nat.mul_lt_mul_of_lt_of_lt hih hsq
  have h1 : D - k = D - (k - 1) - 1 := by omega
  have h2 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [h1, h2]
  exact hpair (k - 1) (by omega) (by omega)

theorem blockProd_ge_pow_m_succ (m k : Nat) : (m + 1) ^ k ≤ blockProd m k := by
  induction k with
  | zero => simp [blockProd]
  | succ k ih =>
    unfold blockProd
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul ih (by omega)

/-- **ZERO-LOSS SHIFT LOWER BOUND:**
    For ALL `k ≥ 2` and ALL minimal-smooth-LCM collisions `L_k(m) = L_k(n)` with `m ≥ n + k`:
      1. `C_k := S_k((2k - 1)!) / (k! * (L_k(0) / k)) ≥ 1`
      2. `C_k * ∏_{i=1}^k (m + i) ≤ ∏_{t=-(k-1)}^{k-1} (D + t) < D^(2k - 1)`
      3. `(m + 1)^k < D^(2k - 1)` (eliminating the entire `(m+k)^π(k)` loss!). -/
theorem zero_loss_shift_lower_bound {m n k : Nat} (hk : k ≥ 2) (hmn : m ≥ n + k)
    (hLk : Lk m k = Lk n k) (hms : MinimalSmoothLCM m k) :
    let D := m - n
    let Ck := smoothPart k (fact (2 * k - 1)) / (fact k * (Lk0 k / k))
    Ck ≥ 1 ∧ Ck * blockProd m k ≤ shiftWindowProd D k ∧ (m + 1) ^ k < D ^ (2 * k - 1) := by
  intro D Ck
  have hk1 : k ≥ 1 := by omega
  have hkdvd : k ∣ Lk0 k := k_dvd_Lk0 hk1
  have hLk0_div_pos : Lk0 k / k ≥ 1 := nat_div_pos (Nat.le_of_dvd (Lk0_pos k) hkdvd) hk1
  have hden_pos : fact k * (Lk0 k / k) ≥ 1 := Nat.mul_pos (fact_pos k) hLk0_div_pos
  have hdvd_C : fact k * (Lk0 k / k) ∣ smoothPart k (fact (2 * k - 1)) :=
    factorial_mul_Lk0_div_k_dvd_Sk_two_k_sub_one_fact hk1
  have hCk_pos : Ck ≥ 1 :=
    nat_div_pos (Nat.le_of_dvd (smoothPart_pos k _ (fact_pos (2 * k - 1))) hdvd_C) hden_pos
  have hCk_mul : Ck * (fact k * (Lk0 k / k)) = smoothPart k (fact (2 * k - 1)) :=
    Nat.div_mul_cancel hdvd_C
  have hS_le : blockSmoothProd m k ≤ fact k * (Lk0 k / k) :=
    Nat.le_of_dvd hden_pos (prod_Sk_dvd_factorial_mul_Lk0_div_k hk1 hms)
  have hwin_le : blockRoughProd m k * smoothPart k (fact (2 * k - 1)) ≤ shiftWindowProd D k :=
    Nat.le_of_dvd (blockProd_pos _ _) (shift_window_dvd hk1 hmn hLk)
  have hmain : Ck * blockProd m k ≤ shiftWindowProd D k := by
    calc Ck * blockProd m k
        = Ck * (blockSmoothProd m k * blockRoughProd m k) := by rw [blockSmoothProd_eq_prod]
      _ = blockRoughProd m k * (Ck * blockSmoothProd m k) := by
            rw [Nat.mul_comm (blockSmoothProd m k) (blockRoughProd m k),
                Nat.mul_left_comm Ck (blockRoughProd m k) (blockSmoothProd m k)]
      _ ≤ blockRoughProd m k * (Ck * (fact k * (Lk0 k / k))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left Ck hS_le)
      _ = blockRoughProd m k * smoothPart k (fact (2 * k - 1)) := by rw [hCk_mul]
      _ ≤ shiftWindowProd D k := hwin_le
  have hlt : shiftWindowProd D k < D ^ (2 * k - 1) := shiftWindowProd_lt_pow hk (by omega)
  have hpow : (m + 1) ^ k < D ^ (2 * k - 1) := by
    calc (m + 1) ^ k
        ≤ blockProd m k := blockProd_ge_pow_m_succ m k
      _ = 1 * blockProd m k := (Nat.one_mul _).symm
      _ ≤ Ck * blockProd m k := Nat.mul_le_mul_right _ hCk_pos
      _ ≤ shiftWindowProd D k := hmain
      _ < D ^ (2 * k - 1) := hlt
  exact ⟨hCk_pos, hmain, hpow⟩

/-! ## Section 12: Unconditional Elimination of Minimal-Smooth-LCM Collisions for `k = 1, 2, 3` -/

/-- For `k = 1`, no collision `L_1(m) = L_1(n)` with `m ≥ n + 1` exists. -/
theorem no_collision_k1 {m n : Nat} (hmn : m ≥ n + 1) (hLk : Lk m 1 = Lk n 1) : False := by
  simp only [Lk, Nat.lcm_one_left] at hLk
  omega

/-- For `k = 2`, no minimal-smooth-LCM collision `L_2(m) = L_2(n)` with `m ≥ n + 2` exists. -/
theorem no_collision_k2 {m n : Nat} (hmn : m ≥ n + 2)
    (hLk : Lk m 2 = Lk n 2) (hms : MinimalSmoothLCM m 2) : False := by
  have hratio := minimal_smooth_blockProd_ratio_bound (k := 2) (by omega) hLk hms
  have hLk0_2 : Lk0 2 = 2 := by decide
  rw [hLk0_2] at hratio
  have hle : blockProd m 2 ≤ blockProd n 2 := nat_le_of_mul_le_mul_right hratio (by omega)
  have hbm : blockProd m 2 = (m + 1) * (m + 2) := by simp [blockProd]
  have hbn : blockProd n 2 = (n + 1) * (n + 2) := by simp [blockProd]
  rw [hbm, hbn] at hle
  have hlt : (n + 1) * (n + 2) < (m + 1) * (m + 2) :=
    Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  omega

/-- For `k = 3`, the exact 2-adic residue-class exclusion forces `m ≡ 0 (mod 4)` and `n ≡ 0 (mod 4)`,
    collapsing `blockSmoothProd m 3 = 6 = blockSmoothProd n 3` and killing all collisions unconditionally! -/
theorem no_collision_k3 {m n : Nat} (hmn : m ≥ n + 3)
    (hLk : Lk m 3 = Lk n 3) (hms_m : MinimalSmoothLCM m 3) (hms_n : MinimalSmoothLCM n 3) : False := by
  have hp2 : IsPrime 2 := (isPrimeB_eq_true_iff 2).mp (by decide)
  have hp3 : IsPrime 3 := (isPrimeB_eq_true_iff 3).mp (by decide)
  have hep2 : ep 2 3 = 1 := by decide
  have hep3 : ep 3 3 = 1 := by decide
  have hsmooth6 : ∀ a, MinimalSmoothLCM a 3 → blockSmoothProd a 3 = 6 := by
    intro a hms
    have h4a : 4 ∣ a := by
      have hndvd : ∀ i, 1 ≤ i → i ≤ 3 → ¬ (4 ∣ a + i) := by
        intro i hi1 hi3
        have := hms 2 hp2 (by omega) i hi1 hi3
        rw [hep2] at this
        simpa using this
      exact unique_residue_when_k_eq_pred_pow (k := 3) (Q := 4) rfl hndvd
    rcases h4a with ⟨q, hq⟩
    have hv2 : vp 2 (blockProd a 3) = 1 := by
      rw [vp_eq_iff (by omega) (blockProd_pos a 3)]
      have hba : blockProd a 3 = (4 * q + 1) * (4 * q + 2) * (4 * q + 3) := by
        simp [blockProd, hq]
      rw [hba]
      constructor
      · refine ⟨(4 * q + 1) * (2 * q + 1) * (4 * q + 3), ?_⟩
        rw [Nat.pow_one]
        have : 4 * q + 2 = 2 * (2 * q + 1) := by omega
        rw [this]
        rw [Nat.mul_left_comm (4 * q + 1) 2, Nat.mul_assoc 2]
      · intro h4
        have h4' : 4 ∣ (4 * q + 1) * (4 * q + 2) * (4 * q + 3) := by simpa using h4
        have hmod : ((4 * q + 1) * (4 * q + 2) * (4 * q + 3)) % 4 = 2 := by
          rw [Nat.mul_mod, Nat.mul_mod (4 * q + 1)]
          have h1 : (4 * q + 1) % 4 = 1 := by omega
          have h2 : (4 * q + 2) % 4 = 2 := by omega
          have h3 : (4 * q + 3) % 4 = 3 := by omega
          rw [h1, h2, h3]
        have hmod0 : ((4 * q + 1) * (4 * q + 2) * (4 * q + 3)) % 4 = 0 :=
          Nat.mod_eq_zero_of_dvd h4'
        omega
    have hv3 : vp 3 (blockProd a 3) = 1 := by
      have hbound : ∀ i, 1 ≤ i → i ≤ 3 → vp 3 (a + i) ≤ 1 := by
        intro i hi1 hi3
        have hnd := hms 3 hp3 (by omega) i hi1 hi3
        rw [hep3] at hnd
        have := vp_lt_of_not_pow_dvd hp3.1 (by omega) hnd
        omega
      rw [vp_blockProd_eq_sumRange_countMult hp3 hbound]
      simp only [sumRange, Nat.pow_one, Nat.zero_add]
      have hge := countMult_ge_div 3 a 3 (by omega)
      have hle := countMult_le_ceil_div 3 a 3 (by omega)
      omega
    unfold blockSmoothProd
    apply eq_of_forall_prime_vp_eq (smoothPart_pos 3 _ (blockProd_pos a 3)) (by omega)
    intro p hp
    rw [vp_smoothPart (blockProd_pos a 3) hp]
    by_cases hp3le : p ≤ 3
    · simp only [hp3le, ↓reduceIte]
      have hp2ge := hp.1
      have hcases : p = 2 ∨ p = 3 := by omega
      rcases hcases with rfl | rfl
      · rw [hv2]; decide
      · rw [hv3]; decide
    · simp only [hp3le, ↓reduceIte]
      have hnd : ¬ (p ∣ 6) := by
        intro h
        have hle6 := Nat.le_of_dvd (by omega) h
        have h6 : p = 6 := by
          by_cases h5 : p = 5
          · subst h5; exact absurd h (by decide)
          · by_cases h4' : p = 4
            · subst h4'; exact absurd h (by decide)
            · omega
        subst h6
        have h2d : 2 ∣ 6 := by decide
        rcases hp.2 2 h2d with h1 | h2 <;> omega
      have hlt := vp_lt_of_not_pow_dvd (r := 1) hp.1 (by omega : 6 ≥ 1) (by rw [Nat.pow_one]; exact hnd)
      omega
  have hsm : blockSmoothProd m 3 = 6 := hsmooth6 m hms_m
  have hsn : blockSmoothProd n 3 = 6 := hsmooth6 n hms_n
  have hrough : blockRoughProd m 3 = blockRoughProd n 3 := blockRoughProd_eq_of_Lk_eq hLk
  have hprod_eq : blockProd m 3 = blockProd n 3 := by
    rw [← blockSmoothProd_eq_prod m 3, ← blockSmoothProd_eq_prod n 3, hsm, hsn, hrough]
  have hbm : blockProd m 3 = (m + 1) * (m + 2) * (m + 3) := by simp [blockProd]
  have hbn : blockProd n 3 = (n + 1) * (n + 2) * (n + 3) := by simp [blockProd]
  rw [hbm, hbn] at hprod_eq
  have hlt : (n + 1) * (n + 2) * (n + 3) < (m + 1) * (m + 2) * (m + 3) :=
    Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)) (by omega)
  omega

/-! ## Section 13: Axiom Audit -/


end Erdos677MinimalSmoothLCM
