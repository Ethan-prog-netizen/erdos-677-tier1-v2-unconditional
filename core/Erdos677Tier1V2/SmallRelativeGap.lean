/-
  Erdős Problem #677 — Small Relative Gap & Unconditional Shift Lower Bounds
  Pure Lean 4.14.0 formalization (zero external dependencies, zero `sorry`,
  zero custom `axiom`, zero `native_decide`).

  Proves unconditionally for all integers k ≥ 1 and m ≥ n + k with
  L_k(m) = L_k(n) (and D := m - n):
    1. `lcmRange_dvd_shift_window`:
         L_k(m) ∣ L_{2k-1}(D - k)
    2. `prodRange_dvd_fact_mul_lcmRange`:
         ∏_{i=1}^k (m + i) ∣ (k - 1)! · L_k(m)
    3. `fact_mul_lcmRange_dvd_lcm0_mul_prodRange`:
         r! · L_r(N) ∣ L_r(0) · ∏_{j=1}^r (N + j)
    4. `shift_window_exact_divisibility` & `shift_window_power_bound`:
         (2k - 1)! · ∏_{i=1}^k (m + i) ∣ L_{2k-1}(0) · (k - 1)! · ∏_{t=1}^{2k-1} (D - k + t)
         and (for k ≥ 2): (2k - 1)! · m^k < L_{2k-1}(0) · (k - 1)! · D^{2k-1}
    5. `mechanism_C_ratio_product_divisibility`, `mechanism_C_linear_gap_ineq`, `erdos677_k2`:
         k · A · B ∣ L_k(0) with gcd(A, B) = 1, A > B ≥ 1,
         (B + 1) · (n + 1)^k ≤ B · (n + 1 + D)^k,
         and L_2(m) ≠ L_2(n) for all m ≥ n + 2
    6. `large_prime_le_D_add_k_sub_one`, `mechanism_B_cofactor_adjusted_bound`,
       `mechanism_B_pigeonhole_bound`:
         - Every prime p > k dividing L_k(m) satisfies p ≤ D + k - 1
         - (2k - 1)! · P ∣ ∏_{t=1}^{2k-1} (D - k + t) ≤ D^{2k-1} for any (2k-1)-rough P ∣ L_k(m)
         - If > d · (2k - 1) distinct primes > k divide L_k(m), then (k + 1)^{d+1} ≤ D + k - 1
    7. `upper_ratio_exact_divisibility`:
         k · ∏_{i=1}^k (m + i) ∣ L_k(0) · ∏_{j=1}^k (n + j)
-/

namespace Erdos677SmallRelativeGap

/-! ## Section 1: Core Definitions & Elementary Helpers -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def prodRange (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prodRange a k * (a + k + 1)

def lcmRange (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.lcm (lcmRange a k) (a + k + 1)

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem fact_zero : fact 0 = 1 := rfl
theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl
theorem prodRange_zero (a : Nat) : prodRange a 0 = 1 := rfl
theorem prodRange_succ (a k : Nat) : prodRange a (k + 1) = prodRange a k * (a + k + 1) := rfl
theorem lcmRange_zero (a : Nat) : lcmRange a 0 = 1 := rfl
theorem lcmRange_succ (a k : Nat) : lcmRange a (k + 1) = Nat.lcm (lcmRange a k) (a + k + 1) := rfl

theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  intro n
  have haux : ∀ k m, m < k → P m := by
    intro k
    induction k with
    | zero => intro m hm; omega
    | succ k ih =>
      intro m hm
      apply h m
      intro r hr
      exact ih r (by omega)
  exact haux (n + 1) n (Nat.lt_succ_self n)

theorem div_pos_of_le {a b : Nat} (hle : b ≤ a) (hb : 0 < b) : 0 < a / b := by
  have h1 : 1 ≤ a / b := (Nat.le_div_iff_mul_le hb).mpr (by simpa using hle)
  omega

theorem div_le_div_of_le {a b c : Nat} (hab : a ≤ b) : a / c ≤ b / c := by
  cases c with
  | zero => simp
  | succ c' =>
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos c')).mpr
      (Nat.le_trans (by rw [Nat.mul_comm]; exact Nat.mul_div_le a (c' + 1)) hab)

theorem dvd_of_dvd_add_left {d a b : Nat} (hb : d ∣ b) (hab : d ∣ a + b) : d ∣ a := by
  rcases hb with ⟨x, rfl⟩
  rcases hab with ⟨y, hy⟩
  refine ⟨y - x, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

theorem dvd_of_dvd_add_right {d a b : Nat} (ha : d ∣ a) (hab : d ∣ a + b) : d ∣ b := by
  rw [Nat.add_comm] at hab
  exact dvd_of_dvd_add_left ha hab

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [fact_succ]; exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_dvd_fact_of_le {m n : Nat} (h : m ≤ n) : fact m ∣ fact n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact Nat.dvd_refl _
  | succ n ih =>
    by_cases heq : m = n + 1
    · subst heq; exact Nat.dvd_refl _
    · rw [fact_succ]
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem prodRange_pos (a k : Nat) : 0 < prodRange a k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [prodRange_succ]; exact Nat.mul_pos ih (Nat.succ_pos _)

theorem lcm_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < Nat.lcm a b := by
  unfold Nat.lcm
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hdv : Nat.gcd a b ∣ a * b := Nat.dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_mul_right a b)
  have hle : Nat.gcd a b ≤ a * b := Nat.le_of_dvd (Nat.mul_pos ha hb) hdv
  exact div_pos_of_le hle hg

theorem lcmRange_pos (a k : Nat) : 0 < lcmRange a k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [lcmRange_succ]; exact lcm_pos ih (Nat.succ_pos _)

theorem dvd_lcmRange {a k i : Nat} (hi1 : 1 ≤ i) (hik : i ≤ k) : a + i ∣ lcmRange a k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [lcmRange_succ]
    by_cases h : i = k + 1
    · subst h
      exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem lcmRange_dvd {a k M : Nat} (h : ∀ i, 1 ≤ i → i ≤ k → a + i ∣ M) : lcmRange a k ∣ M := by
  induction k with
  | zero => exact Nat.one_dvd M
  | succ k ih =>
    rw [lcmRange_succ]
    apply Nat.lcm_dvd
    · exact ih (fun i hi1 hik => h i hi1 (Nat.le_succ_of_le hik))
    · exact h (k + 1) (Nat.succ_pos k) (Nat.le_refl _)

theorem lcmRange_dvd_prodRange (a k : Nat) : lcmRange a k ∣ prodRange a k := by
  apply lcmRange_dvd
  intro i hi1 hik
  induction k with
  | zero => omega
  | succ k ih =>
    rw [prodRange_succ]
    by_cases h : i = k + 1
    · subst h
      exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

/-! ## Section 2: Elementary GCD, Coprimality & Prime Divisibility -/

theorem gcd_dvd_mul_of_coprime {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  have h1 : Nat.gcd (a * c) (b * c) = c := by
    rw [Nat.gcd_mul_right, hcop, Nat.one_mul]
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd (Nat.dvd_mul_right a c) hdvd
  rwa [h1] at h2

theorem mul_dvd_of_coprime {a b c : Nat} (hcop : Nat.gcd a b = 1) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  rcases ha with ⟨k, rfl⟩
  have hbk : b ∣ k := gcd_dvd_mul_of_coprime (by rw [Nat.gcd_comm]; exact hcop) hb
  rcases hbk with ⟨m, rfl⟩
  exact ⟨m, by rw [Nat.mul_assoc]⟩

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hgd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hgd with h1 | hp_eq
  · right
    exact gcd_dvd_mul_of_coprime h1 h
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

theorem IsPrime.coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) : Nat.gcd p a = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | h2
  · exact h1
  · exfalso
    apply hnd
    rw [← h2]
    exact Nat.gcd_dvd_right p a

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  revert hn
  refine nat_strong_ind (P := fun n => 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n) ?_ n
  intro n ih hn
  by_cases hpr : ∀ d, d ∣ n → d = 1 ∨ d = n
  · exact ⟨n, ⟨hn, hpr⟩, Nat.dvd_refl n⟩
  · have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      cases Classical.em (∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n) with
      | inl h => exact h
      | inr h =>
        exfalso
        apply hpr
        intro d hd
        cases Classical.em (d = 1 ∨ d = n) with
        | inl h1 => exact h1
        | inr h2 =>
          exfalso
          exact h ⟨d, hd, fun h1 => h2 (Or.inl h1), fun h3 => h2 (Or.inr h3)⟩
    rcases hex with ⟨d, hdn, hd1, hdn_ne⟩
    have hd_pos : 0 < d := by
      cases d with
      | zero =>
        rcases hdn with ⟨k, hk⟩
        simp at hk
        omega
      | succ d' => exact Nat.succ_pos d'
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
    rcases ih d (by omega) (by omega) with ⟨p, hp, hpd⟩
    exact ⟨p, hp, Nat.dvd_trans hpd hdn⟩

/-! ## Section 3: Exact p-adic Valuation `vp` -/

def vp (p : Nat) (n : Nat) : Nat :=
  if h : 2 ≤ p ∧ 0 < n ∧ p ∣ n then
    1 + vp p (n / p)
  else
    0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2.1 h.1

theorem vp_of_not_dvd {p n : Nat} (h : ¬ p ∣ n) : vp p n = 0 := by
  unfold vp
  simp [h]

theorem vp_one {p : Nat} (hp : 2 ≤ p) : vp p 1 = 0 :=
  vp_of_not_dvd (fun h => by have := Nat.le_of_dvd Nat.zero_lt_one h; omega)

theorem vp_mul_prime {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) : vp p (p * n) = 1 + vp p n := by
  conv => lhs; unfold vp
  have hcond : 2 ≤ p ∧ 0 < p * n ∧ p ∣ p * n :=
    ⟨hp, Nat.mul_pos (by omega) hn, Nat.dvd_mul_right p n⟩
  rw [dif_pos hcond, Nat.mul_div_right n (by omega)]

theorem pow_vp_dvd (p n : Nat) (hn : 0 < n) : p ^ vp p n ∣ n := by
  revert hn
  refine nat_strong_ind (P := fun n => 0 < n → p ^ vp p n ∣ n) ?_ n
  intro n ih hn
  unfold vp
  split
  · rename_i h
    have hdiv_lt : n / p < n := Nat.div_lt_self h.2.1 h.1
    have hdiv_pos : 0 < n / p := div_pos_of_le (Nat.le_of_dvd h.2.1 h.2.2) (by omega)
    have hsub := ih (n / p) hdiv_lt hdiv_pos
    rw [Nat.add_comm 1, Nat.pow_succ]
    rcases hsub with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : n / p * p = n := Nat.div_mul_cancel h.2.2
    calc n = n / p * p := hmul.symm
      _ = (p ^ vp p (n / p) * k) * p := congrArg (· * p) hk
      _ = p ^ vp p (n / p) * p * k := by rw [Nat.mul_right_comm]
  · simp

theorem not_pow_succ_vp_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) : ¬ p ^ (vp p n + 1) ∣ n := by
  revert hn
  refine nat_strong_ind (P := fun n => 0 < n → ¬ p ^ (vp p n + 1) ∣ n) ?_ n
  intro n ih hn
  unfold vp
  split
  · rename_i h
    have hdiv_lt : n / p < n := Nat.div_lt_self h.2.1 h.1
    have hdiv_pos : 0 < n / p := div_pos_of_le (Nat.le_of_dvd h.2.1 h.2.2) (by omega)
    have hsub := ih (n / p) hdiv_lt hdiv_pos
    intro hdvd
    apply hsub
    have hrew : 1 + vp p (n / p) + 1 = (vp p (n / p) + 1) + 1 := by omega
    rw [hrew, Nat.pow_succ] at hdvd
    rcases hdvd with ⟨k, hk⟩
    have hmul : n / p * p = n := Nat.div_mul_cancel h.2.2
    have heq : (n / p) * p = (p ^ (vp p (n / p) + 1) * k) * p := by
      calc (n / p) * p = n := hmul
        _ = p ^ (vp p (n / p) + 1) * p * k := hk
        _ = (p ^ (vp p (n / p) + 1) * k) * p := by rw [Nat.mul_right_comm]
    exact ⟨k, Nat.eq_of_mul_eq_mul_right (by omega) heq⟩
  · rename_i h
    simp only [Nat.zero_add, Nat.pow_one]
    intro hdvd
    exact h ⟨hp, hn, hdvd⟩

theorem pow_dvd_iff_le_vp {p n e : Nat} (hp : 2 ≤ p) (hn : 0 < n) : p ^ e ∣ n ↔ e ≤ vp p n := by
  constructor
  · intro hdvd
    by_cases hle : e ≤ vp p n
    · exact hle
    · exfalso
      have hgt : vp p n + 1 ≤ e := by omega
      exact not_pow_succ_vp_dvd hp hn (Nat.dvd_trans (Nat.pow_dvd_pow p hgt) hdvd)
  · intro hle
    exact Nat.dvd_trans (Nat.pow_dvd_pow p hle) (pow_vp_dvd p n hn)

theorem vp_mul {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    vp p (a * b) = vp p a + vp p b := by
  have h1 : vp p a + vp p b ≤ vp p (a * b) := by
    rw [← pow_dvd_iff_le_vp hp.1 (Nat.mul_pos ha hb), Nat.pow_add]
    exact Nat.mul_dvd_mul (pow_vp_dvd p a ha) (pow_vp_dvd p b hb)
  have h2 : vp p (a * b) ≤ vp p a + vp p b := by
    by_cases hle : vp p (a * b) ≤ vp p a + vp p b
    · exact hle
    · exfalso
      have hgt : vp p a + vp p b + 1 ≤ vp p (a * b) := by omega
      have hdvd : p ^ (vp p a + vp p b + 1) ∣ a * b :=
        (pow_dvd_iff_le_vp hp.1 (Nat.mul_pos ha hb)).mpr hgt
      rcases pow_vp_dvd p a ha with ⟨qa, hqa⟩
      rcases pow_vp_dvd p b hb with ⟨qb, hqb⟩
      have hqa_nd : ¬ p ∣ qa := by
        intro hq
        rcases hq with ⟨r, hr⟩
        apply not_pow_succ_vp_dvd hp.1 ha
        refine ⟨r, ?_⟩
        calc a = p ^ vp p a * qa := hqa
          _ = p ^ vp p a * (p * r) := by rw [hr]
          _ = p ^ (vp p a + 1) * r := by rw [Nat.pow_succ, Nat.mul_assoc]
      have hqb_nd : ¬ p ∣ qb := by
        intro hq
        rcases hq with ⟨r, hr⟩
        apply not_pow_succ_vp_dvd hp.1 hb
        refine ⟨r, ?_⟩
        calc b = p ^ vp p b * qb := hqb
          _ = p ^ vp p b * (p * r) := by rw [hr]
          _ = p ^ (vp p b + 1) * r := by rw [Nat.pow_succ, Nat.mul_assoc]
      rcases hdvd with ⟨r, hr⟩
      have hmul : p ^ (vp p a + vp p b) * (p * r) = p ^ (vp p a + vp p b) * (qa * qb) := by
        calc p ^ (vp p a + vp p b) * (p * r)
            = p ^ (vp p a + vp p b + 1) * r := by rw [Nat.pow_succ, Nat.mul_assoc]
          _ = a * b := hr.symm
          _ = (p ^ vp p a * qa) * (p ^ vp p b * qb) := by conv => lhs; rw [hqa, hqb]
          _ = (p ^ vp p a * p ^ vp p b) * (qa * qb) := by
              rw [Nat.mul_assoc, ← Nat.mul_assoc qa, Nat.mul_comm qa (p ^ vp p b),
                  Nat.mul_assoc (p ^ vp p b), ← Nat.mul_assoc]
          _ = p ^ (vp p a + vp p b) * (qa * qb) := by rw [Nat.pow_add]
      have hpow_pos : 0 < p ^ (vp p a + vp p b) := Nat.pow_pos (by have := hp.1; omega)
      have hqab : qa * qb = p * r := (Nat.eq_of_mul_eq_mul_left hpow_pos hmul).symm
      rcases hp.dvd_mul ⟨r, hqab⟩ with hpa | hpb
      · exact hqa_nd hpa
      · exact hqb_nd hpb
  omega

theorem dvd_iff_forall_prime_vp_le {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    a ∣ b ↔ ∀ p, IsPrime p → vp p a ≤ vp p b := by
  constructor
  · intro hab p hp
    rw [← pow_dvd_iff_le_vp hp.1 hb]
    exact Nat.dvd_trans (pow_vp_dvd p a ha) hab
  · intro hvp
    suffices hmain : ∀ a, 0 < a → ∀ b, 0 < b → (∀ p, IsPrime p → vp p a ≤ vp p b) → a ∣ b by
      exact hmain a ha b hb hvp
    refine nat_strong_ind
      (P := fun a => 0 < a → ∀ b, 0 < b → (∀ p, IsPrime p → vp p a ≤ vp p b) → a ∣ b) ?_
    intro a ih ha b hb hvp
    by_cases ha1 : a = 1
    · subst ha1; exact Nat.one_dvd b
    · rcases exists_prime_dvd (by omega : 2 ≤ a) with ⟨p, hp, hpa⟩
      have hvpa : 1 ≤ vp p a := (pow_dvd_iff_le_vp hp.1 ha).mp (by simpa using hpa)
      have hvpb : 1 ≤ vp p b := Nat.le_trans hvpa (hvp p hp)
      have hpb : p ∣ b := by simpa using (pow_dvd_iff_le_vp hp.1 hb).mpr hvpb
      rcases hpa with ⟨a', rfl⟩
      rcases hpb with ⟨b', rfl⟩
      have ha'_pos : 0 < a' := Nat.pos_of_mul_pos_left ha
      have hb'_pos : 0 < b' := Nat.pos_of_mul_pos_left hb
      have ha'_lt : a' < p * a' := by
        have := hp.1
        calc a' = 1 * a' := (Nat.one_mul a').symm
          _ < p * a' := Nat.mul_lt_mul_of_pos_right (by omega) ha'_pos
      have hsub : a' ∣ b' := by
        apply ih a' ha'_lt ha'_pos b' hb'_pos
        intro q hq
        have hqab := hvp q hq
        rw [vp_mul hq (by have := hp.1; omega) ha'_pos,
            vp_mul hq (by have := hp.1; omega) hb'_pos] at hqab
        omega
      exact Nat.mul_dvd_mul_left p hsub

theorem vp_lcm {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    vp p (Nat.lcm a b) = max (vp p a) (vp p b) := by
  have hlpos := lcm_pos ha hb
  have h1 : max (vp p a) (vp p b) ≤ vp p (Nat.lcm a b) := by
    apply Nat.max_le.mpr
    constructor
    · exact (dvd_iff_forall_prime_vp_le ha hlpos).mp (Nat.dvd_lcm_left a b) p hp
    · exact (dvd_iff_forall_prime_vp_le hb hlpos).mp (Nat.dvd_lcm_right a b) p hp
  have h2 : vp p (Nat.lcm a b) ≤ max (vp p a) (vp p b) := by
    have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
    have hmin : min (vp p a) (vp p b) ≤ vp p (Nat.gcd a b) := by
      rw [← pow_dvd_iff_le_vp hp.1 hg_pos]
      apply Nat.dvd_gcd
      · exact (pow_dvd_iff_le_vp hp.1 ha).mpr (Nat.min_le_left _ _)
      · exact (pow_dvd_iff_le_vp hp.1 hb).mpr (Nat.min_le_right _ _)
    have hprod : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
    have hvp_eq : vp p (Nat.gcd a b) + vp p (Nat.lcm a b) = vp p a + vp p b := by
      rw [← vp_mul hp hg_pos hlpos, hprod, vp_mul hp ha hb]
    omega
  omega

theorem vp_lcmRange_exists {p a k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) :
    ∃ i0, 1 ≤ i0 ∧ i0 ≤ k ∧ vp p (a + i0) = vp p (lcmRange a k) ∧
      ∀ i, 1 ≤ i → i ≤ k → vp p (a + i) ≤ vp p (a + i0) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨1, Nat.le_refl 1, Nat.le_refl 1, ?_, ?_⟩
      · rw [lcmRange_succ, lcmRange_zero, Nat.lcm_one_left]
      · intro i hi1 hik
        have : i = 1 := by omega
        subst this
        exact Nat.le_refl _
    | succ k' =>
      rcases ih (Nat.succ_pos k') with ⟨i0, hi0_1, hi0_k, hi0_eq, hi0_max⟩
      rw [lcmRange_succ, vp_lcm hp (lcmRange_pos a (k' + 1)) (Nat.succ_pos _)]
      have hlast_eq : (a + (k' + 1)).succ = a + (k' + 2) := rfl
      rw [hlast_eq]
      by_cases hcmp : vp p (a + (k' + 2)) ≤ vp p (lcmRange a (k' + 1))
      · refine ⟨i0, hi0_1, Nat.le_succ_of_le hi0_k, ?_, ?_⟩
        · rw [hi0_eq]
          omega
        · intro i hi1 hik
          by_cases hlast : i = k' + 2
          · subst hlast
            rw [hi0_eq]
            exact hcmp
          · exact hi0_max i hi1 (by omega)
      · refine ⟨k' + 2, by omega, Nat.le_refl _, ?_, ?_⟩
        · omega
        · intro i hi1 hik
          by_cases hlast : i = k' + 2
          · subst hlast
            exact Nat.le_refl _
          · have h1 := hi0_max i hi1 (by omega)
            rw [hi0_eq] at h1
            omega

/-! ## Section 4: Master p-adic Valuation Identity for `prodRange` -/

theorem exists_dvd_in_range {a k d : Nat} (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ d ∣ a + j := by
  have hlt : a % d < d := Nat.mod_lt a (by omega)
  refine ⟨d - a % d, by omega, by omega, ?_⟩
  have hdiv : d * (a / d) + a % d = a := Nat.div_add_mod a d
  refine ⟨a / d + 1, ?_⟩
  rw [Nat.mul_succ]
  omega

theorem vp_shift_eq_vp_diff {p a k i0 i : Nat} (hp : IsPrime p)
    (hi0_1 : 1 ≤ i0) (hi0_k : i0 ≤ k)
    (hmax : ∀ j, 1 ≤ j → j ≤ k → vp p (a + j) ≤ vp p (a + i0))
    (hi1 : 1 ≤ i) (hik : i ≤ k) (hne : i ≠ i0) :
    vp p (a + i) = vp p (if i < i0 then i0 - i else i - i0) := by
  let δ := if i < i0 then i0 - i else i - i0
  have hδ_pos : 1 ≤ δ := by
    by_cases hlt : i < i0 <;> simp [δ, hlt] <;> omega
  have hδ_lt_k : δ ≤ k := by
    by_cases hlt : i < i0 <;> simp [δ, hlt] <;> omega
  let e := vp p δ
  have hpe_dvd_δ : p ^ e ∣ δ := pow_vp_dvd p δ (by omega)
  have hpe_le_δ : p ^ e ≤ δ := Nat.le_of_dvd (by omega) hpe_dvd_δ
  have hpe_pos : 1 ≤ p ^ e := Nat.pow_pos (by have := hp.1; omega)
  rcases exists_dvd_in_range (a := a) hpe_pos (Nat.le_trans hpe_le_δ hδ_lt_k) with ⟨j, hj1, hjk, hj_dvd⟩
  have he_le_M : e ≤ vp p (a + i0) :=
    Nat.le_trans ((pow_dvd_iff_le_vp hp.1 (by omega)).mp hj_dvd) (hmax j hj1 hjk)
  have hpe_dvd_i0 : p ^ e ∣ a + i0 := (pow_dvd_iff_le_vp hp.1 (by omega)).mpr he_le_M
  have hpe_dvd_i : p ^ e ∣ a + i := by
    by_cases hlt : i < i0
    · have hrel : a + i + δ = a + i0 := by simp [δ, hlt]; omega
      exact dvd_of_dvd_add_left hpe_dvd_δ (hrel ▸ hpe_dvd_i0)
    · have hrel : a + i0 + δ = a + i := by simp [δ, hlt]; omega
      rw [← hrel]
      exact Nat.dvd_add hpe_dvd_i0 hpe_dvd_δ
  have hge : e ≤ vp p (a + i) := (pow_dvd_iff_le_vp hp.1 (by omega)).mp hpe_dvd_i
  change vp p (a + i) = e
  by_cases heq : e = vp p (a + i0)
  · have hle := hmax i hi1 hik
    omega
  · have he_lt : e + 1 ≤ vp p (a + i0) := by omega
    have hpe1_dvd_i0 : p ^ (e + 1) ∣ a + i0 := (pow_dvd_iff_le_vp hp.1 (by omega)).mpr he_lt
    have hnot : ¬ p ^ (e + 1) ∣ a + i := by
      intro hpe1_dvd_i
      apply not_pow_succ_vp_dvd hp.1 (by omega : 0 < δ)
      by_cases hlt : i < i0
      · have hrel : a + i + δ = a + i0 := by simp [δ, hlt]; omega
        exact dvd_of_dvd_add_right hpe1_dvd_i (hrel ▸ hpe1_dvd_i0)
      · have hrel : a + i0 + δ = a + i := by simp [δ, hlt]; omega
        exact dvd_of_dvd_add_right hpe1_dvd_i0 (hrel ▸ hpe1_dvd_i)
    have hlt_vp : vp p (a + i) < e + 1 := by
      by_cases hge1 : e + 1 ≤ vp p (a + i)
      · exfalso
        exact hnot ((pow_dvd_iff_le_vp hp.1 (by omega)).mpr hge1)
      · omega
    omega

theorem vp_prodRange_prefix {p a k i0 : Nat} (hp : IsPrime p)
    (hi0_1 : 1 ≤ i0) (hi0_k : i0 ≤ k)
    (hmax : ∀ j, 1 ≤ j → j ≤ k → vp p (a + j) ≤ vp p (a + i0)) :
    ∀ m, m ≤ k →
      vp p (prodRange a m) =
        (if i0 ≤ m then vp p (a + i0) else 0) +
        (if i0 ≤ m then vp p (fact (i0 - 1)) else vp p (fact (i0 - 1)) - vp p (fact (i0 - 1 - m))) +
        (if i0 ≤ m then vp p (fact (m - i0)) else 0) := by
  intro m hm
  induction m with
  | zero =>
    rw [prodRange_zero, vp_one hp.1]
    have hnot : ¬ i0 ≤ 0 := by omega
    simp [hnot]
  | succ m ih =>
    rw [prodRange_succ, vp_mul hp (prodRange_pos a m) (Nat.succ_pos _), ih (Nat.le_of_succ_le hm)]
    have hadd_eq : (a + m).succ = a + (m + 1) := rfl
    rw [hadd_eq]
    by_cases hlt : m + 1 < i0
    · have h1 : ¬ i0 ≤ m := by omega
      have h2 : ¬ i0 ≤ m + 1 := by omega
      have hsh := vp_shift_eq_vp_diff hp hi0_1 hi0_k hmax (Nat.succ_pos m) hm (by omega)
      simp only [hlt, ite_true] at hsh
      change vp p (a + (m + 1)) = vp p (i0 - (m + 1)) at hsh
      have hfact_eq : fact (i0 - 1 - m) = (i0 - (m + 1)) * fact (i0 - 1 - (m + 1)) := by
        have hidx : i0 - 1 - m = (i0 - 1 - (m + 1)) + 1 := by omega
        rw [hidx, fact_succ]
        have hidx2 : i0 - 1 - (m + 1) + 1 = i0 - (m + 1) := by omega
        rw [hidx2]
      have hv_step : vp p (fact (i0 - 1 - m)) =
          vp p (i0 - (m + 1)) + vp p (fact (i0 - 1 - (m + 1))) := by
        rw [hfact_eq, vp_mul hp (by omega) (fact_pos _)]
      have hv_le : vp p (fact (i0 - 1 - m)) ≤ vp p (fact (i0 - 1)) :=
        (dvd_iff_forall_prime_vp_le (fact_pos _) (fact_pos _)).mp
          (fact_dvd_fact_of_le (by omega)) p hp
      simp only [h1, h2, ite_false]
      rw [hsh]
      omega
    · by_cases heq : m + 1 = i0
      · have h1 : ¬ i0 ≤ m := by omega
        have h2 : i0 ≤ m + 1 := by omega
        have hsub0 : i0 - 1 - m = 0 := by omega
        have hsub1 : m + 1 - i0 = 0 := by omega
        simp only [h1, h2, hsub0, hsub1, ite_false, ite_true, fact_zero, vp_one hp.1]
        rw [heq]
        omega
      · have h1 : i0 ≤ m := by omega
        have h2 : i0 ≤ m + 1 := by omega
        have hnotlt : ¬ m + 1 < i0 := by omega
        have hsh := vp_shift_eq_vp_diff hp hi0_1 hi0_k hmax (Nat.succ_pos m) hm (by omega)
        simp only [hnotlt, ite_false] at hsh
        change vp p (a + (m + 1)) = vp p (m + 1 - i0) at hsh
        have hfact_eq : fact (m + 1 - i0) = (m + 1 - i0) * fact (m - i0) := by
          have hidx : m + 1 - i0 = (m - i0) + 1 := by omega
          conv => lhs; rw [hidx, fact_succ]
          rw [← hidx]
        have hv_step : vp p (fact (m + 1 - i0)) =
            vp p (m + 1 - i0) + vp p (fact (m - i0)) := by
          rw [hfact_eq, vp_mul hp (by omega) (fact_pos _)]
        simp only [h1, h2, ite_true]
        rw [hsh, hv_step]
        omega

theorem vp_prodRange_eq {p a k i0 : Nat} (hp : IsPrime p)
    (hi0_1 : 1 ≤ i0) (hi0_k : i0 ≤ k)
    (hi0_eq : vp p (a + i0) = vp p (lcmRange a k))
    (hmax : ∀ j, 1 ≤ j → j ≤ k → vp p (a + j) ≤ vp p (a + i0)) :
    vp p (prodRange a k) =
      vp p (lcmRange a k) + vp p (fact (i0 - 1)) + vp p (fact (k - i0)) := by
  have h := vp_prodRange_prefix hp hi0_1 hi0_k hmax k (Nat.le_refl k)
  simp only [hi0_k, ite_true, hi0_eq] at h
  exact h

/-! ## Section 5: Binomial Divisibility & Legendre Bound -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_eq_zero_of_lt {x y : Nat} (h : x < y) : binom x y = 0 := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => omega
    | succ y' => rfl
  | succ x ih =>
    cases y with
    | zero => omega
    | succ y' =>
      unfold binom
      rw [ih (by omega), ih (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold binom
    rw [ih, binom_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem fact_mul_fact_mul_binom (a b : Nat) :
    fact a * fact b * binom (a + b) a = fact (a + b) := by
  suffices h : ∀ n a b, a + b = n → fact a * fact b * binom (a + b) a = fact (a + b) by
    exact h (a + b) a b rfl
  intro n
  induction n with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    rfl
  | succ n ih =>
    intro a b hab
    cases a with
    | zero =>
      simp [fact_zero, binom]
    | succ a' =>
      cases b with
      | zero =>
        simp [fact_zero, binom_self]
      | succ b' =>
        have hrew : a' + 1 + (b' + 1) = (a' + (b' + 1)) + 1 := by omega
        have h1 := ih a' (b' + 1) (by omega)
        have h2 := ih (a' + 1) b' (by omega)
        have hrew2 : a' + 1 + b' = a' + (b' + 1) := by omega
        rw [hrew2] at h2
        rw [hrew]
        unfold binom
        rw [Nat.mul_add]
        have t1 : fact (a' + 1) * fact (b' + 1) * binom (a' + (b' + 1)) a' =
            (a' + 1) * fact (a' + (b' + 1)) := by
          calc fact (a' + 1) * fact (b' + 1) * binom (a' + (b' + 1)) a'
              = ((a' + 1) * fact a') * fact (b' + 1) * binom (a' + (b' + 1)) a' := rfl
            _ = (a' + 1) * (fact a' * fact (b' + 1) * binom (a' + (b' + 1)) a') := by
                rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (fact a')]
            _ = (a' + 1) * fact (a' + (b' + 1)) := by rw [h1]
        have t2 : fact (a' + 1) * fact (b' + 1) * binom (a' + (b' + 1)) (a' + 1) =
            (b' + 1) * fact (a' + (b' + 1)) := by
          calc fact (a' + 1) * fact (b' + 1) * binom (a' + (b' + 1)) (a' + 1)
              = fact (a' + 1) * ((b' + 1) * fact b') * binom (a' + (b' + 1)) (a' + 1) := rfl
            _ = (b' + 1) * (fact (a' + 1) * fact b' * binom (a' + (b' + 1)) (a' + 1)) := by
                rw [Nat.mul_left_comm (fact (a' + 1)), Nat.mul_assoc]
            _ = (b' + 1) * fact (a' + (b' + 1)) := by rw [h2]
        rw [t1, t2, ← Nat.add_mul, fact_succ]
        have hsum : a' + 1 + (b' + 1) = a' + (b' + 1) + 1 := by omega
        rw [hsum]

theorem fact_mul_fact_dvd_fact (a b : Nat) : fact a * fact b ∣ fact (a + b) :=
  ⟨binom (a + b) a, (fact_mul_fact_mul_binom a b).symm⟩

theorem fact_dvd_prodRange (a r : Nat) : fact r ∣ prodRange a r := by
  have hmul : fact a * prodRange a r = fact (a + r) := by
    induction r with
    | zero => simp [prodRange_zero]
    | succ r ih =>
      rw [prodRange_succ, ← Nat.mul_assoc, ih]
      have hrew : a + (r + 1) = (a + r) + 1 := by omega
      rw [hrew, fact_succ, Nat.mul_comm]
  have hdvd : fact a * fact r ∣ fact a * prodRange a r := by
    rw [hmul]
    exact fact_mul_fact_dvd_fact a r
  rcases hdvd with ⟨q, hq⟩
  exact ⟨q, Nat.eq_of_mul_eq_mul_left (fact_pos a) (by rw [← Nat.mul_assoc]; exact hq)⟩

theorem vp_fact_legendre {p n : Nat} (hp : IsPrime p) :
    vp p (fact n) = n / p + vp p (fact (n / p)) := by
  induction n with
  | zero =>
    simp [fact_zero, vp_one hp.1]
  | succ n ih =>
    rw [fact_succ, vp_mul hp (Nat.succ_pos n) (fact_pos n), ih]
    by_cases hdvd : p ∣ n + 1
    · rcases hdvd with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        cases q with
        | zero => simp at hq
        | succ q' => exact Nat.succ_pos q'
      have hdiv_succ : (n + 1) / p = q := by
        rw [hq, Nat.mul_div_right q (by have := hp.1; omega)]
      have hdiv_n : n / p = q - 1 := by
        have hlt : n < p * q := by omega
        have hge : p * (q - 1) ≤ n := by
          have : p * q = p * (q - 1) + p := by
            cases q with | zero => omega | succ q' => simp [Nat.mul_succ]
          have := hp.1
          omega
        have h1 : q - 1 ≤ n / p :=
          (Nat.le_div_iff_mul_le (by have := hp.1; omega)).mpr (by rw [Nat.mul_comm]; exact hge)
        have h2 : n / p < q :=
          (Nat.div_lt_iff_lt_mul (by have := hp.1; omega)).mpr (by rw [Nat.mul_comm]; exact hlt)
        omega
      have hv_n1 : vp p (n + 1) = 1 + vp p q := by
        rw [hq, vp_mul_prime hp.1 hq_pos]
      have hfq : fact q = q * fact (q - 1) := by
        cases q with | zero => omega | succ q' => rfl
      have hv_fq : vp p (fact q) = vp p q + vp p (fact (q - 1)) := by
        rw [hfq, vp_mul hp hq_pos (fact_pos _)]
      rw [hv_n1, hdiv_succ, hdiv_n, hv_fq]
      omega
    · have hv0 : vp p (n + 1) = 0 := vp_of_not_dvd hdvd
      have hdiv_eq : (n + 1) / p = n / p := by
        have hmod : (n + 1) % p ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
        have hdm1 := Nat.div_add_mod n p
        have hdm2 := Nat.div_add_mod (n + 1) p
        have hm1 : n % p < p := Nat.mod_lt n (by have := hp.1; omega)
        have hm2 : (n + 1) % p < p := Nat.mod_lt (n + 1) (by have := hp.1; omega)
        have hdiv_le : n / p ≤ (n + 1) / p := div_le_div_of_le (Nat.le_succ n)
        by_cases hgt : n / p + 1 ≤ (n + 1) / p
        · exfalso
          have : p * (n / p) + p ≤ p * ((n + 1) / p) := by
            calc p * (n / p) + p = p * (n / p + 1) := (Nat.mul_succ p (n / p)).symm
              _ ≤ p * ((n + 1) / p) := Nat.mul_le_mul_left p hgt
          omega
        · omega
      rw [hv0, hdiv_eq]
      omega

theorem pow_vp_binom_le {p r a b : Nat} (hp : IsPrime p) (hab : a + b + 1 = r) :
    p ^ (vp p (fact r) - vp p (fact a) - vp p (fact b)) ≤ r := by
  suffices hmain : ∀ r a b, a + b + 1 = r →
      p ^ (vp p (fact r) - vp p (fact a) - vp p (fact b)) ≤ r by
    exact hmain r a b hab
  refine nat_strong_ind
    (P := fun r => ∀ a b, a + b + 1 = r → p ^ (vp p (fact r) - vp p (fact a) - vp p (fact b)) ≤ r) ?_
  intro r ih a b hab
  have hr_pos : 1 ≤ r := by omega
  by_cases hlt : r < p
  · have hvr : vp p (fact r) = 0 := by
      rw [vp_fact_legendre hp, Nat.div_eq_of_lt hlt, fact_zero, vp_one hp.1]
    simp [hvr, hr_pos]
  · have hr_ge_p : p ≤ r := by omega
    have hrp_lt : r / p < r := Nat.div_lt_self hr_pos hp.1
    rw [vp_fact_legendre hp (n := r), vp_fact_legendre hp (n := a), vp_fact_legendre hp (n := b)]
    have hdm_r := Nat.div_add_mod r p
    have hdm_a := Nat.div_add_mod a p
    have hdm_b := Nat.div_add_mod b p
    have hmr : r % p < p := Nat.mod_lt r (by have := hp.1; omega)
    have hma : a % p < p := Nat.mod_lt a (by have := hp.1; omega)
    have hmb : b % p < p := Nat.mod_lt b (by have := hp.1; omega)
    have hsum_le : a / p + b / p ≤ r / p := by
      have hmul : p * (a / p + b / p) ≤ r := by rw [Nat.mul_add]; omega
      exact (Nat.le_div_iff_mul_le (by have := hp.1; omega)).mpr (by rw [Nat.mul_comm]; exact hmul)
    have hsum_ge : r / p ≤ a / p + b / p + 1 := by
      have hlt_mul : r < p * (a / p + b / p + 2) := by rw [Nat.mul_add, Nat.mul_add]; omega
      have hlt_div : r / p < a / p + b / p + 2 :=
        (Nat.div_lt_iff_lt_mul (by have := hp.1; omega)).mpr (by rw [Nat.mul_comm]; exact hlt_mul)
      omega
    have hvp_sub_le : vp p (fact (a / p)) + vp p (fact (b / p)) ≤ vp p (fact (r / p)) := by
      have h1 : fact (a / p) * fact (b / p) ∣ fact (a / p + b / p) := fact_mul_fact_dvd_fact _ _
      have h2 : fact (a / p + b / p) ∣ fact (r / p) := fact_dvd_fact_of_le hsum_le
      have h3 := (dvd_iff_forall_prime_vp_le (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)).mp
        (Nat.dvd_trans h1 h2) p hp
      rwa [vp_mul hp (fact_pos _) (fact_pos _)] at h3
    by_cases hcase : a / p + b / p = r / p
    · have hdiff : r / p + vp p (fact (r / p)) - (a / p + vp p (fact (a / p))) -
          (b / p + vp p (fact (b / p))) =
          vp p (fact (r / p)) - vp p (fact (a / p)) - vp p (fact (b / p)) := by omega
      rw [hdiff]
      by_cases ha0 : a / p = 0
      · have hb_eq : b / p = r / p := by omega
        rw [ha0, hb_eq, fact_zero, vp_one hp.1, Nat.sub_zero, Nat.sub_self, Nat.pow_zero]
        exact hr_pos
      · have ha_pos : 1 ≤ a / p := Nat.pos_of_ne_zero ha0
        have hsum_step : a / p - 1 + b / p + 1 = r / p := by omega
        have hstep := ih (r / p) hrp_lt (a / p - 1) (b / p) hsum_step
        have hfact_mono : vp p (fact (a / p - 1)) ≤ vp p (fact (a / p)) :=
          (dvd_iff_forall_prime_vp_le (fact_pos _) (fact_pos _)).mp
            (fact_dvd_fact_of_le (Nat.sub_le (a / p) 1)) p hp
        have hexp_le : vp p (fact (r / p)) - vp p (fact (a / p)) - vp p (fact (b / p)) ≤
            vp p (fact (r / p)) - vp p (fact (a / p - 1)) - vp p (fact (b / p)) := by omega
        calc p ^ (vp p (fact (r / p)) - vp p (fact (a / p)) - vp p (fact (b / p)))
            ≤ p ^ (vp p (fact (r / p)) - vp p (fact (a / p - 1)) - vp p (fact (b / p))) :=
              Nat.pow_le_pow_right (by have := hp.1; omega) hexp_le
          _ ≤ r / p := hstep
          _ ≤ r := Nat.div_le_self r p
    · have hcase1 : a / p + b / p + 1 = r / p := by omega
      have hdiff : r / p + vp p (fact (r / p)) - (a / p + vp p (fact (a / p))) -
          (b / p + vp p (fact (b / p))) =
          (vp p (fact (r / p)) - vp p (fact (a / p)) - vp p (fact (b / p))) + 1 := by omega
      rw [hdiff, Nat.pow_succ]
      have hstep := ih (r / p) hrp_lt (a / p) (b / p) hcase1
      calc p ^ (vp p (fact (r / p)) - vp p (fact (a / p)) - vp p (fact (b / p))) * p
          ≤ (r / p) * p := Nat.mul_le_mul_right p hstep
        _ ≤ r := by rw [Nat.mul_comm]; exact Nat.mul_div_le r p

theorem vp_fact_sub_le_vp_lcm0 {p r a b : Nat} (hp : IsPrime p) (hab : a + b + 1 = r) :
    vp p (fact r) ≤ vp p (lcmRange 0 r) + vp p (fact a) + vp p (fact b) := by
  let e := vp p (fact r) - vp p (fact a) - vp p (fact b)
  have hpe_le : p ^ e ≤ r := pow_vp_binom_le hp hab
  have hpe_pos : 1 ≤ p ^ e := Nat.pow_pos (by have := hp.1; omega)
  have hpe_dvd : p ^ e ∣ lcmRange 0 r := by
    have h := dvd_lcmRange (a := 0) (k := r) (i := p ^ e) hpe_pos hpe_le
    simpa using h
  have he_le : e ≤ vp p (lcmRange 0 r) := (pow_dvd_iff_le_vp hp.1 (lcmRange_pos 0 r)).mp hpe_dvd
  omega

/-! ## Section 6: Exact Divisibility Sandwich (Theorems 1, 2, 3, 4, 7) -/

/-- Theorem 2: Exact lower bound on L_k(m): ∏_{i=1}^k (m+i) ∣ (k-1)! · L_k(m). -/
theorem prodRange_dvd_fact_mul_lcmRange (m k : Nat) (hk : 1 ≤ k) :
    prodRange m k ∣ fact (k - 1) * lcmRange m k := by
  rw [dvd_iff_forall_prime_vp_le (prodRange_pos m k) (Nat.mul_pos (fact_pos _) (lcmRange_pos m k))]
  intro p hp
  rcases vp_lcmRange_exists (a := m) hp hk with ⟨i0, hi0_1, hi0_k, hi0_eq, hmax⟩
  rw [vp_prodRange_eq hp hi0_1 hi0_k hi0_eq hmax, vp_mul hp (fact_pos _) (lcmRange_pos m k)]
  have hbin : fact (i0 - 1) * fact (k - i0) ∣ fact (k - 1) := by
    have hsum : (i0 - 1) + (k - i0) = k - 1 := by omega
    rw [← hsum]
    exact fact_mul_fact_dvd_fact (i0 - 1) (k - i0)
  have hvp_bin := (dvd_iff_forall_prime_vp_le
    (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)).mp hbin p hp
  rw [vp_mul hp (fact_pos _) (fact_pos _)] at hvp_bin
  omega

/-- Theorem 3: Exact upper bound on L_r(N): r! · L_r(N) ∣ L_r(0) · ∏_{j=1}^r (N+j). -/
theorem fact_mul_lcmRange_dvd_lcm0_mul_prodRange (N r : Nat) (hr : 1 ≤ r) :
    fact r * lcmRange N r ∣ lcmRange 0 r * prodRange N r := by
  rw [dvd_iff_forall_prime_vp_le
    (Nat.mul_pos (fact_pos r) (lcmRange_pos N r))
    (Nat.mul_pos (lcmRange_pos 0 r) (prodRange_pos N r))]
  intro p hp
  rcases vp_lcmRange_exists (a := N) hp hr with ⟨j0, hj0_1, hj0_r, hj0_eq, hmax⟩
  rw [vp_mul hp (fact_pos r) (lcmRange_pos N r),
      vp_mul hp (lcmRange_pos 0 r) (prodRange_pos N r),
      vp_prodRange_eq hp hj0_1 hj0_r hj0_eq hmax]
  have hleg := vp_fact_sub_le_vp_lcm0 (a := j0 - 1) (b := r - j0) (r := r) hp (by omega)
  omega

/-- Theorem 1: Shift-window LCM divisibility: L_k(m) = L_k(n) → L_k(m) ∣ L_{2k-1}(D - k). -/
theorem lcmRange_dvd_shift_window {m n k : Nat} (hk : 1 ≤ k) (hmn : n + k ≤ m)
    (heq : lcmRange m k = lcmRange n k) :
    lcmRange m k ∣ lcmRange (m - n - k) (2 * k - 1) := by
  rw [dvd_iff_forall_prime_vp_le (lcmRange_pos m k) (lcmRange_pos _ _)]
  intro p hp
  rcases vp_lcmRange_exists (a := m) hp hk with ⟨i0, hi0_1, hi0_k, hi0_eq, _⟩
  rcases vp_lcmRange_exists (a := n) hp hk with ⟨j0, hj0_1, hj0_k, hj0_eq, _⟩
  let e := vp p (lcmRange m k)
  have hpe_m : p ^ e ∣ m + i0 := (pow_dvd_iff_le_vp hp.1 (by omega)).mpr (by omega)
  have hpe_n : p ^ e ∣ n + j0 :=
    (pow_dvd_iff_le_vp hp.1 (by omega)).mpr (by rw [hj0_eq, ← heq]; exact Nat.le_refl _)
  have hsub_eq : (n + j0) + ((m - n - k) + (k + i0 - j0)) = m + i0 := by omega
  have hpe_diff : p ^ e ∣ (m - n - k) + (k + i0 - j0) :=
    dvd_of_dvd_add_right hpe_n (hsub_eq ▸ hpe_m)
  have hidx_dvd : (m - n - k) + (k + i0 - j0) ∣ lcmRange (m - n - k) (2 * k - 1) :=
    dvd_lcmRange (by omega) (by omega)
  exact (pow_dvd_iff_le_vp hp.1 (lcmRange_pos _ _)).mp (Nat.dvd_trans hpe_diff hidx_dvd)

/-- Theorem 4a: Exact global shift divisibility. -/
theorem shift_window_exact_divisibility {m n k : Nat} (hk : 1 ≤ k) (hmn : n + k ≤ m)
    (heq : lcmRange m k = lcmRange n k) :
    fact (2 * k - 1) * prodRange m k ∣
      lcmRange 0 (2 * k - 1) * fact (k - 1) * prodRange (m - n - k) (2 * k - 1) := by
  have h1 : prodRange m k ∣ fact (k - 1) * lcmRange m k :=
    prodRange_dvd_fact_mul_lcmRange m k hk
  have h2 : lcmRange m k ∣ lcmRange (m - n - k) (2 * k - 1) :=
    lcmRange_dvd_shift_window hk hmn heq
  have h3 : fact (2 * k - 1) * lcmRange (m - n - k) (2 * k - 1) ∣
      lcmRange 0 (2 * k - 1) * prodRange (m - n - k) (2 * k - 1) :=
    fact_mul_lcmRange_dvd_lcm0_mul_prodRange (m - n - k) (2 * k - 1) (by omega)
  have hstep1 : fact (2 * k - 1) * prodRange m k ∣
      fact (k - 1) * (fact (2 * k - 1) * lcmRange (m - n - k) (2 * k - 1)) := by
    have ha : fact (2 * k - 1) * prodRange m k ∣ fact (2 * k - 1) * (fact (k - 1) * lcmRange m k) :=
      Nat.mul_dvd_mul_left _ h1
    have hb : fact (2 * k - 1) * (fact (k - 1) * lcmRange m k) ∣
        fact (2 * k - 1) * (fact (k - 1) * lcmRange (m - n - k) (2 * k - 1)) :=
      Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ h2)
    have hcomm : fact (2 * k - 1) * (fact (k - 1) * lcmRange (m - n - k) (2 * k - 1)) =
        fact (k - 1) * (fact (2 * k - 1) * lcmRange (m - n - k) (2 * k - 1)) := by
      rw [Nat.mul_left_comm]
    rw [← hcomm]
    exact Nat.dvd_trans ha hb
  have hstep2 : fact (k - 1) * (fact (2 * k - 1) * lcmRange (m - n - k) (2 * k - 1)) ∣
      fact (k - 1) * (lcmRange 0 (2 * k - 1) * prodRange (m - n - k) (2 * k - 1)) :=
    Nat.mul_dvd_mul_left _ h3
  have hcomm2 : fact (k - 1) * (lcmRange 0 (2 * k - 1) * prodRange (m - n - k) (2 * k - 1)) =
      lcmRange 0 (2 * k - 1) * fact (k - 1) * prodRange (m - n - k) (2 * k - 1) := by
    rw [Nat.mul_left_comm, Nat.mul_assoc]
  rw [← hcomm2]
  exact Nat.dvd_trans hstep1 hstep2

theorem diff_sq_le_sq (D b : Nat) (hb : b ≤ D) : (D - b) * (D + b) ≤ D * D := by
  have hD : D = (D - b) + b := by omega
  have h1 : (D - b) * (D + b) + b * b = D * D := by
    conv => rhs; rw [hD]
    have h2 : D + b = (D - b) + b + b := by omega
    rw [h2, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hc : b * (D - b) = (D - b) * b := Nat.mul_comm b (D - b)
    omega
  omega

/-- Helper: prodRange (D - t - 1) (2*t + 1) ≤ D^(2*t + 1). -/
theorem prodRange_centered_le_pow (D t : Nat) (hDt : t + 1 ≤ D) :
    prodRange (D - (t + 1)) (2 * t + 1) ≤ D ^ (2 * t + 1) := by
  induction t with
  | zero =>
    rw [show 2 * 0 + 1 = 1 from rfl, prodRange_succ, prodRange_zero, Nat.one_mul, Nat.pow_one]
    omega
  | succ t ih =>
    have hsplit : ∀ a r, prodRange a (r + 1) = (a + 1) * prodRange (a + 1) r := by
      intro a r
      induction r with
      | zero => simp [prodRange_succ, prodRange_zero]
      | succ r ihr =>
        rw [prodRange_succ, ihr, Nat.mul_assoc, prodRange_succ]
        have : a + 1 + r + 1 = a + (r + 1) + 1 := by omega
        rw [this]
    have h2t3 : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    rw [h2t3, prodRange_succ, hsplit]
    have hsub : D - (t + 1 + 1) + 1 = D - (t + 1) := by omega
    have hhi : D - (t + 1 + 1) + (2 * t + 1 + 1) + 1 = D + (t + 1) := by omega
    rw [hsub, hhi]
    have hih := ih (by omega)
    have hpair : (D - (t + 1)) * (D + (t + 1)) ≤ D * D := diff_sq_le_sq D (t + 1) (by omega)
    calc (D - (t + 1)) * prodRange (D - (t + 1)) (2 * t + 1) * (D + (t + 1))
        = prodRange (D - (t + 1)) (2 * t + 1) * ((D - (t + 1)) * (D + (t + 1))) := by
          rw [Nat.mul_comm (D - (t + 1)), Nat.mul_assoc]
      _ ≤ D ^ (2 * t + 1) * (D * D) := Nat.mul_le_mul hih hpair
      _ = D ^ (2 * t + 1 + 2) := by
          rw [Nat.pow_succ D (2 * t + 1 + 1), Nat.pow_succ D (2 * t + 1), Nat.mul_assoc]

theorem pow_lt_prodRange (m k : Nat) (hk : 1 ≤ k) : m ^ k < prodRange m k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [prodRange_succ, prodRange_zero, Nat.one_mul, Nat.pow_one]
      omega
    | succ k' =>
      rw [prodRange_succ, Nat.pow_succ]
      have h1 := ih (Nat.succ_pos k')
      have h2 : m < m + (k' + 1) + 1 := by omega
      cases m with
      | zero =>
        have hp := prodRange_pos 0 (k' + 1)
        exact Nat.mul_pos hp (Nat.succ_pos _)
      | succ m' =>
        exact Nat.mul_lt_mul_of_lt_of_le' h1 (Nat.le_of_lt h2) (Nat.succ_pos m')

/-- Theorem 4b: Strict integer power bound for all k ≥ 2. -/
theorem shift_window_power_bound {m n k : Nat} (hk : 2 ≤ k) (hmn : n + k ≤ m)
    (heq : lcmRange m k = lcmRange n k) :
    fact (2 * k - 1) * m ^ k < lcmRange 0 (2 * k - 1) * fact (k - 1) * (m - n) ^ (2 * k - 1) := by
  have hdvd := shift_window_exact_divisibility (by omega) hmn heq
  have hle : fact (2 * k - 1) * prodRange m k ≤
      lcmRange 0 (2 * k - 1) * fact (k - 1) * prodRange (m - n - k) (2 * k - 1) :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (lcmRange_pos _ _) (fact_pos _)) (prodRange_pos _ _)) hdvd
  have hpow_lt : fact (2 * k - 1) * m ^ k < fact (2 * k - 1) * prodRange m k :=
    Nat.mul_lt_mul_of_pos_left (pow_lt_prodRange m k (by omega)) (fact_pos _)
  have hcent : prodRange (m - n - k) (2 * k - 1) ≤ (m - n) ^ (2 * k - 1) := by
    have hk1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    have hk2 : k = (k - 1) + 1 := by omega
    rw [hk1]
    conv => lhs; rw [hk2]
    exact prodRange_centered_le_pow (m - n) (k - 1) (by omega)
  have hle2 : lcmRange 0 (2 * k - 1) * fact (k - 1) * prodRange (m - n - k) (2 * k - 1) ≤
      lcmRange 0 (2 * k - 1) * fact (k - 1) * (m - n) ^ (2 * k - 1) :=
    Nat.mul_le_mul_left _ hcent
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpow_lt hle) hle2

/-- Theorem 7: Exact upper ratio divisibility: k · ∏_{i=1}^k (m+i) ∣ L_k(0) · ∏_{j=1}^k (n+j). -/
theorem upper_ratio_exact_divisibility {m n k : Nat} (hk : 1 ≤ k)
    (heq : lcmRange m k = lcmRange n k) :
    k * prodRange m k ∣ lcmRange 0 k * prodRange n k := by
  have h1 : prodRange m k ∣ fact (k - 1) * lcmRange m k := prodRange_dvd_fact_mul_lcmRange m k hk
  have h2 : fact k * lcmRange n k ∣ lcmRange 0 k * prodRange n k :=
    fact_mul_lcmRange_dvd_lcm0_mul_prodRange n k hk
  have hfk : fact k = k * fact (k - 1) := by
    cases k with | zero => omega | succ k' => rfl
  rw [← heq, hfk, Nat.mul_assoc] at h2
  exact Nat.dvd_trans (Nat.mul_dvd_mul_left k h1) h2

/-! ## Section 7: Mechanism C — Exact Ratio Factorization & Small-k Linear Gap -/

theorem prodRange_strict_mono {m n k : Nat} (hk : 1 ≤ k) (hmn : n < m) :
    prodRange n k < prodRange m k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [prodRange_succ, prodRange_zero, prodRange_succ, prodRange_zero, Nat.one_mul, Nat.one_mul]
      omega
    | succ k' =>
      rw [prodRange_succ, prodRange_succ]
      exact Nat.mul_lt_mul_of_lt_of_le' (ih (Nat.succ_pos k')) (by omega) (Nat.succ_pos _)

theorem prodRange_mul_pow_le {m n : Nat} (hmn : n ≤ m) :
    ∀ k, 1 ≤ k → prodRange m k * (n + 1) ^ k ≤ prodRange n k * (m + 1) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      rw [prodRange_succ, prodRange_zero, prodRange_succ, prodRange_zero,
          Nat.one_mul, Nat.one_mul, Nat.pow_one, Nat.pow_one]
      exact Nat.le_of_eq (Nat.mul_comm _ _)
    | succ k'' =>
      rw [prodRange_succ, prodRange_succ, Nat.pow_succ, Nat.pow_succ]
      have hstep : (m + (k'' + 1) + 1) * (n + 1) ≤ (n + (k'' + 1) + 1) * (m + 1) := by
        have h1 : (m + (k'' + 1) + 1) * (n + 1) = (m + 1) * (n + 1) + (k'' + 1) * (n + 1) := by
          rw [Nat.add_right_comm m (k'' + 1) 1, Nat.add_mul]
        have h2 : (n + (k'' + 1) + 1) * (m + 1) = (m + 1) * (n + 1) + (k'' + 1) * (m + 1) := by
          rw [Nat.add_right_comm n (k'' + 1) 1, Nat.add_mul, Nat.mul_comm (n + 1) (m + 1)]
        rw [h1, h2]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left (k'' + 1) (by omega)) _
      have hih := ih (Nat.succ_pos k'')
      calc prodRange m (k'' + 1) * (m + (k'' + 1) + 1) * ((n + 1) ^ (k'' + 1) * (n + 1))
          = (prodRange m (k'' + 1) * (n + 1) ^ (k'' + 1)) * ((m + (k'' + 1) + 1) * (n + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (m + (k'' + 1) + 1), ← Nat.mul_assoc]
        _ ≤ (prodRange n (k'' + 1) * (m + 1) ^ (k'' + 1)) * ((n + (k'' + 1) + 1) * (m + 1)) :=
            Nat.mul_le_mul hih hstep
        _ = prodRange n (k'' + 1) * (n + (k'' + 1) + 1) * ((m + 1) ^ (k'' + 1) * (m + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm ((m + 1) ^ (k'' + 1)), ← Nat.mul_assoc]

/-- Theorem 5a: Exact Mechanism C divisibility: k · A · B ∣ L_k(0) with gcd(A,B) = 1, A > B ≥ 1. -/
theorem mechanism_C_ratio_product_divisibility {m n k : Nat} (hk : 1 ≤ k) (hmn : n < m)
    (heq : lcmRange m k = lcmRange n k) :
    let g := Nat.gcd (prodRange m k) (prodRange n k)
    let A := prodRange m k / g
    let B := prodRange n k / g
    Nat.gcd A B = 1 ∧ 1 ≤ B ∧ B < A ∧ k * A * B ∣ lcmRange 0 k := by
  intro g A B
  have hPm_pos := prodRange_pos m k
  have hPn_pos := prodRange_pos n k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hPm_pos
  have hg_dvd_m : g ∣ prodRange m k := Nat.gcd_dvd_left _ _
  have hg_dvd_n : g ∣ prodRange n k := Nat.gcd_dvd_right _ _
  have hA_mul : g * A = prodRange m k := Nat.mul_div_cancel' hg_dvd_m
  have hB_mul : g * B = prodRange n k := Nat.mul_div_cancel' hg_dvd_n
  have hA_pos : 0 < A := Nat.pos_of_mul_pos_left (hA_mul ▸ hPm_pos)
  have hB_pos : 0 < B := Nat.pos_of_mul_pos_left (hB_mul ▸ hPn_pos)
  have hcop : Nat.gcd A B = 1 := by
    have hmul : g * Nat.gcd A B = g := by
      rw [← Nat.gcd_mul_left, hA_mul, hB_mul]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by rw [hmul, Nat.mul_one])
  have hBA : B < A := by
    have hlt := prodRange_strict_mono hk hmn
    rw [← hA_mul, ← hB_mul] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hdvd : k * A * B ∣ lcmRange 0 k := by
    rw [dvd_iff_forall_prime_vp_le
      (Nat.mul_pos (Nat.mul_pos (by omega) hA_pos) hB_pos) (lcmRange_pos 0 k)]
    intro p hp
    rw [vp_mul hp (Nat.mul_pos (by omega) hA_pos) hB_pos,
        vp_mul hp (by omega) hA_pos]
    rcases vp_lcmRange_exists (a := m) hp hk with ⟨i0, hi0_1, hi0_k, hi0_eq, hmax_m⟩
    rcases vp_lcmRange_exists (a := n) hp hk with ⟨j0, hj0_1, hj0_k, hj0_eq, hmax_n⟩
    have hvp_m := vp_prodRange_eq hp hi0_1 hi0_k hi0_eq hmax_m
    have hvp_n := vp_prodRange_eq hp hj0_1 hj0_k hj0_eq hmax_n
    rw [← hA_mul, vp_mul hp hg_pos hA_pos] at hvp_m
    rw [← hB_mul, vp_mul hp hg_pos hB_pos] at hvp_n
    have hzero : vp p A = 0 ∨ vp p B = 0 := by
      by_cases hpa : p ∣ A
      · right
        apply vp_of_not_dvd
        intro hpb
        have hpd : p ∣ Nat.gcd A B := Nat.dvd_gcd hpa hpb
        rw [hcop] at hpd
        have := Nat.le_of_dvd Nat.zero_lt_one hpd
        have := hp.1
        omega
      · left
        exact vp_of_not_dvd hpa
    have hfk : fact k = k * fact (k - 1) := by
      cases k with | zero => omega | succ k' => rfl
    have hv_fk : vp p (fact k) = vp p k + vp p (fact (k - 1)) := by
      rw [hfk, vp_mul hp (by omega) (fact_pos _)]
    have hbin_m : vp p (fact (i0 - 1)) + vp p (fact (k - i0)) ≤ vp p (fact (k - 1)) := by
      have hd : fact (i0 - 1) * fact (k - i0) ∣ fact (k - 1) := by
        have hs : (i0 - 1) + (k - i0) = k - 1 := by omega
        rw [← hs]
        exact fact_mul_fact_dvd_fact (i0 - 1) (k - i0)
      have h := (dvd_iff_forall_prime_vp_le (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)).mp hd p hp
      rwa [vp_mul hp (fact_pos _) (fact_pos _)] at h
    have hbin_n : vp p (fact (j0 - 1)) + vp p (fact (k - j0)) ≤ vp p (fact (k - 1)) := by
      have hd : fact (j0 - 1) * fact (k - j0) ∣ fact (k - 1) := by
        have hs : (j0 - 1) + (k - j0) = k - 1 := by omega
        rw [← hs]
        exact fact_mul_fact_dvd_fact (j0 - 1) (k - j0)
      have h := (dvd_iff_forall_prime_vp_le (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)).mp hd p hp
      rwa [vp_mul hp (fact_pos _) (fact_pos _)] at h
    have hleg_m := vp_fact_sub_le_vp_lcm0 (a := i0 - 1) (b := k - i0) (r := k) hp (by omega)
    have hleg_n := vp_fact_sub_le_vp_lcm0 (a := j0 - 1) (b := k - j0) (r := k) hp (by omega)
    rw [heq] at hvp_m
    rcases hzero with hA0 | hB0 <;> omega
  exact ⟨hcop, hB_pos, hBA, hdvd⟩

/-- Corollary: Erdős #677 for k = 2 in 5 lines from Mechanism C. -/
theorem erdos677_k2 {m n : Nat} (hmn : n + 2 ≤ m) : lcmRange m 2 ≠ lcmRange n 2 := by
  intro heq
  have hC := mechanism_C_ratio_product_divisibility (k := 2) (by omega) (by omega) heq
  rcases hC with ⟨_, hB1, hBA, hdvd⟩
  have hl2 : lcmRange 0 2 = 2 := by decide
  rw [hl2] at hdvd
  have hle : 2 * (prodRange m 2 / Nat.gcd (prodRange m 2) (prodRange n 2)) *
      (prodRange n 2 / Nat.gcd (prodRange m 2) (prodRange n 2)) ≤ 2 :=
    Nat.le_of_dvd (by omega) hdvd
  have hA2 : 2 ≤ prodRange m 2 / Nat.gcd (prodRange m 2) (prodRange n 2) := by omega
  have hmul : 4 ≤ 2 * (prodRange m 2 / Nat.gcd (prodRange m 2) (prodRange n 2)) *
      (prodRange n 2 / Nat.gcd (prodRange m 2) (prodRange n 2)) := by
    calc 4 = 2 * 2 * 1 := rfl
      _ ≤ 2 * (prodRange m 2 / Nat.gcd (prodRange m 2) (prodRange n 2)) *
          (prodRange n 2 / Nat.gcd (prodRange m 2) (prodRange n 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA2) hB1
  omega

/-- Theorem 5b: Linear-in-(n+1) gap inequality from Mechanism C:
    (B + 1) · (n + 1)^k ≤ B · (m + 1)^k. -/
theorem mechanism_C_linear_gap_ineq {m n k : Nat} (hk : 1 ≤ k) (hmn : n < m)
    (heq : lcmRange m k = lcmRange n k) :
    let g := Nat.gcd (prodRange m k) (prodRange n k)
    let B := prodRange n k / g
    (B + 1) * (n + 1) ^ k ≤ B * (m + 1) ^ k := by
  intro g B
  have hC := mechanism_C_ratio_product_divisibility hk hmn heq
  rcases hC with ⟨_, _, hBA, _⟩
  let A := prodRange m k / g
  have hA_ge : B + 1 ≤ A := hBA
  have hratio : B * prodRange m k = A * prodRange n k := by
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (prodRange_pos m k)
    have hAm : g * A = prodRange m k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hBn : g * B = prodRange n k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc g * (B * prodRange m k) = (g * B) * prodRange m k := by rw [Nat.mul_assoc]
      _ = prodRange n k * (g * A) := by rw [hBn, hAm]
      _ = g * (A * prodRange n k) := by rw [Nat.mul_left_comm, Nat.mul_comm (prodRange n k) A]
  have hcross : prodRange m k * (n + 1) ^ k ≤ prodRange n k * (m + 1) ^ k :=
    prodRange_mul_pow_le (Nat.le_of_lt hmn) k hk
  have h1 : (B + 1) * prodRange n k * (n + 1) ^ k ≤ B * prodRange m k * (n + 1) ^ k := by
    rw [hratio]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA_ge)
  have h2 : B * prodRange m k * (n + 1) ^ k ≤ B * prodRange n k * (m + 1) ^ k := by
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left B hcross
  have h3 : prodRange n k * ((B + 1) * (n + 1) ^ k) ≤ prodRange n k * (B * (m + 1) ^ k) := by
    have hl : prodRange n k * ((B + 1) * (n + 1) ^ k) = (B + 1) * prodRange n k * (n + 1) ^ k := by
      rw [← Nat.mul_assoc, Nat.mul_comm (prodRange n k) (B + 1)]
    have hr : prodRange n k * (B * (m + 1) ^ k) = B * prodRange n k * (m + 1) ^ k := by
      rw [← Nat.mul_assoc, Nat.mul_comm (prodRange n k) B]
    rw [hl, hr]
    exact Nat.le_trans h1 h2
  exact Nat.le_of_mul_le_mul_left h3 (prodRange_pos n k)

/-! ## Section 8: Mechanism B — W_D Cofactor-Adjusted & Pigeonhole Bounds -/

/-- Theorem 6a: Every prime p dividing L_k(m) divides some D - k + t (1 ≤ t ≤ 2k - 1),
    and in particular p ≤ D + k - 1. -/
theorem large_prime_le_D_add_k_sub_one {m n k p : Nat} (hk : 1 ≤ k) (hmn : n + k ≤ m)
    (heq : lcmRange m k = lcmRange n k) (hp : IsPrime p) (hpd : p ∣ lcmRange m k) :
    (∃ t, 1 ≤ t ∧ t ≤ 2 * k - 1 ∧ p ∣ (m - n - k) + t) ∧ p ≤ (m - n) + k - 1 := by
  have hdvd_w : p ∣ lcmRange (m - n - k) (2 * k - 1) :=
    Nat.dvd_trans hpd (lcmRange_dvd_shift_window hk hmn heq)
  have hvp_pos : 1 ≤ vp p (lcmRange (m - n - k) (2 * k - 1)) :=
    (pow_dvd_iff_le_vp hp.1 (lcmRange_pos _ _)).mp (by simpa using hdvd_w)
  rcases vp_lcmRange_exists (a := m - n - k) (k := 2 * k - 1) hp (by omega) with
    ⟨t, ht1, htk, ht_eq, _⟩
  have hpt : p ∣ (m - n - k) + t := by
    have h := (pow_dvd_iff_le_vp hp.1 (by omega : 0 < (m - n - k) + t)).mpr
      (by omega : 1 ≤ vp p ((m - n - k) + t))
    simpa using h
  have hple : p ≤ (m - n - k) + t := Nat.le_of_dvd (by omega) hpt
  exact ⟨⟨t, ht1, htk, hpt⟩, by omega⟩

/-- Theorem 6b: Cofactor-adjusted W_D divisibility and power bound:
    For any (2k - 1)-rough divisor P of L_k(m), (2k - 1)! · P ∣ ∏_{t=1}^{2k-1} (D - k + t) ≤ D^{2k-1}. -/
theorem mechanism_B_cofactor_adjusted_bound {m n k P : Nat} (hk : 1 ≤ k) (hmn : n + k ≤ m)
    (heq : lcmRange m k = lcmRange n k) (hP_dvd : P ∣ lcmRange m k)
    (hrough : ∀ p, IsPrime p → p ∣ P → 2 * k - 1 < p) :
    fact (2 * k - 1) * P ∣ prodRange (m - n - k) (2 * k - 1) ∧
    fact (2 * k - 1) * P ≤ (m - n) ^ (2 * k - 1) := by
  have hcop : Nat.gcd (fact (2 * k - 1)) P = 1 := by
    by_cases hg1 : Nat.gcd (fact (2 * k - 1)) P = 1
    · exact hg1
    · exfalso
      have hg_pos : 0 < Nat.gcd (fact (2 * k - 1)) P := Nat.gcd_pos_of_pos_left P (fact_pos _)
      rcases exists_prime_dvd (by omega : 2 ≤ Nat.gcd (fact (2 * k - 1)) P) with ⟨p, hp, hpg⟩
      have hpf : p ∣ fact (2 * k - 1) := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpP : p ∣ P := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hgt := hrough p hp hpP
      have hp_le : ∀ N, p ∣ fact N → p ≤ N := by
        intro N
        induction N with
        | zero =>
          intro h
          have := Nat.le_of_dvd Nat.zero_lt_one h
          have := hp.1
          omega
        | succ N ihN =>
          intro h
          rw [fact_succ] at h
          rcases hp.dvd_mul h with h1 | h2
          · exact Nat.le_of_dvd (Nat.succ_pos N) h1
          · exact Nat.le_succ_of_le (ihN h2)
      have := hp_le (2 * k - 1) hpf
      omega
  have h1 : fact (2 * k - 1) ∣ prodRange (m - n - k) (2 * k - 1) := fact_dvd_prodRange _ _
  have h2 : P ∣ prodRange (m - n - k) (2 * k - 1) :=
    Nat.dvd_trans hP_dvd (Nat.dvd_trans (lcmRange_dvd_shift_window hk hmn heq) (lcmRange_dvd_prodRange _ _))
  have hdvd : fact (2 * k - 1) * P ∣ prodRange (m - n - k) (2 * k - 1) :=
    mul_dvd_of_coprime hcop h1 h2
  have hle1 : fact (2 * k - 1) * P ≤ prodRange (m - n - k) (2 * k - 1) :=
    Nat.le_of_dvd (prodRange_pos _ _) hdvd
  have hle2 : prodRange (m - n - k) (2 * k - 1) ≤ (m - n) ^ (2 * k - 1) := by
    have hk1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    have hk2 : k = (k - 1) + 1 := by omega
    rw [hk1]
    conv => lhs; rw [hk2]
    exact prodRange_centered_le_pow (m - n) (k - 1) (by omega)
  exact ⟨hdvd, Nat.le_trans hle1 hle2⟩

/-- Product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Distinctness predicate on a list. -/
def NoDup : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

theorem prime_dvd_listProd {p : Nat} (hp : IsPrime p) :
    ∀ qs : List Nat, p ∣ listProd qs → ∃ q ∈ qs, p ∣ q := by
  intro qs
  induction qs with
  | nil =>
    intro h
    have := Nat.le_of_dvd Nat.zero_lt_one h
    have := hp.1
    omega
  | cons q qs ih =>
    intro h
    unfold listProd at h
    rcases hp.dvd_mul h with h1 | h2
    · exact ⟨q, List.mem_cons_self q qs, h1⟩
    · rcases ih h2 with ⟨r, hr, hpr⟩
      exact ⟨r, List.mem_cons_of_mem q hr, hpr⟩

theorem listProd_dvd_of_pairwise_primes {ps : List Nat} {M : Nat}
    (hnd : NoDup ps) (hpr : ∀ p ∈ ps, IsPrime p) (hdvd : ∀ p ∈ ps, p ∣ M) :
    listProd ps ∣ M := by
  induction ps with
  | nil => exact Nat.one_dvd M
  | cons p ps ih =>
    unfold listProd
    rcases hnd with ⟨hnotmem, hnd'⟩
    have hps_dvd : listProd ps ∣ M :=
      ih hnd' (fun q hq => hpr q (List.mem_cons_of_mem p hq))
              (fun q hq => hdvd q (List.mem_cons_of_mem p hq))
    have hp_pr : IsPrime p := hpr p (List.mem_cons_self p ps)
    have hp_dvd : p ∣ M := hdvd p (List.mem_cons_self p ps)
    have hcop : Nat.gcd p (listProd ps) = 1 := by
      apply hp_pr.coprime_of_not_dvd
      intro hdiv
      rcases prime_dvd_listProd hp_pr ps hdiv with ⟨q, hq, hpq⟩
      have hq_pr : IsPrime q := hpr q (List.mem_cons_of_mem p hq)
      rcases hq_pr.2 p hpq with h1 | h2
      · have := hp_pr.1; omega
      · subst h2; exact hnotmem hq
    exact mul_dvd_of_coprime hcop hp_dvd hps_dvd

theorem pow_le_listProd {ps : List Nat} {B : Nat} (hge : ∀ p ∈ ps, B ≤ p) :
    B ^ ps.length ≤ listProd ps := by
  induction ps with
  | nil => exact Nat.le_refl 1
  | cons p ps ih =>
    simp only [List.length_cons, listProd, Nat.pow_succ]
    rw [Nat.mul_comm (B ^ ps.length) B]
    exact Nat.mul_le_mul (hge p (List.mem_cons_self p ps))
      (ih (fun q hq => hge q (List.mem_cons_of_mem p hq)))

theorem length_eq_filter_add_filter_not {α : Type} (xs : List α) (p : α → Bool) :
    xs.length = (xs.filter p).length + (xs.filter (fun x => !p x)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.filter_cons]
    cases p x <;> simp <;> omega

theorem filter_filter_of_imp {α : Type} (xs : List α) (p q : α → Bool)
    (himp : ∀ x, q x = true → p x = true) :
    (xs.filter p).filter q = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hqx : q x
    · cases hpx : p x
      · exact ih
      · simp [hqx, ih]
    · have hpx : p x = true := himp x hqx
      simp [hpx, hqx, ih]

/-- Pigeonhole on lists mapped into {1, ..., R}: if a list has length > d * R,
    some bucket t ∈ {1, ..., R} receives at least d + 1 elements. -/
theorem list_pigeonhole {α : Type} (xs : List α) (f : α → Nat) (R d : Nat)
    (hf : ∀ x ∈ xs, 1 ≤ f x ∧ f x ≤ R) (hlen : d * R < xs.length) :
    ∃ t, 1 ≤ t ∧ t ≤ R ∧ d + 1 ≤ (xs.filter (fun x => decide (f x = t))).length := by
  induction R generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hlen
    | cons x _ =>
      have := hf x (List.mem_cons_self x _)
      omega
  | succ R ih =>
    let pTop : α → Bool := fun x => decide (f x = R + 1)
    let top := xs.filter pTop
    let rest := xs.filter (fun x => !pTop x)
    have hsum : xs.length = top.length + rest.length := length_eq_filter_add_filter_not xs pTop
    by_cases htop : d + 1 ≤ top.length
    · exact ⟨R + 1, Nat.succ_pos R, Nat.le_refl _, htop⟩
    · have hrest_len : d * R < rest.length := by
        have hmul : d * (R + 1) = d * R + d := Nat.mul_succ d R
        omega
      have hf_rest : ∀ x ∈ rest, 1 ≤ f x ∧ f x ≤ R := by
        intro x hx
        have hmem := List.mem_filter.mp hx
        have hfx := hf x hmem.1
        have hne : f x ≠ R + 1 := by
          intro heq
          have hp : pTop x = true := decide_eq_true heq
          simp [pTop, heq] at hmem
        omega
      rcases ih rest hf_rest hrest_len with ⟨t, ht1, htR, hcnt⟩
      refine ⟨t, ht1, Nat.le_succ_of_le htR, ?_⟩
      have hfilt_eq : rest.filter (fun x => decide (f x = t)) =
          xs.filter (fun x => decide (f x = t)) := by
        apply filter_filter_of_imp
        intro x hqx
        have hft : f x = t := of_decide_eq_true hqx
        have hne : f x ≠ R + 1 := by omega
        simp [pTop, hne]
      rw [← hfilt_eq]
      exact hcnt

theorem nodup_filter {ps : List Nat} (p : Nat → Bool) (hnd : NoDup ps) : NoDup (ps.filter p) := by
  induction ps with
  | nil => trivial
  | cons x xs ih =>
    rcases hnd with ⟨hx, hnd'⟩
    simp only [List.filter_cons]
    cases p x
    · exact ih hnd'
    · refine ⟨?_, ih hnd'⟩
      intro hmem
      exact hx (List.mem_filter.mp hmem).1

/-- Theorem 6c: Pigeonhole diagonal-multiplicity bound:
    If > d · (2k - 1) distinct primes > k divide L_k(m), then (k + 1)^{d+1} ≤ D + k - 1. -/
theorem mechanism_B_pigeonhole_bound {m n k d : Nat} {ps : List Nat}
    (hk : 1 ≤ k) (hmn : n + k ≤ m) (heq : lcmRange m k = lcmRange n k)
    (hnd : NoDup ps) (hpr : ∀ p ∈ ps, IsPrime p) (hgt : ∀ p ∈ ps, k < p)
    (hdvd : ∀ p ∈ ps, p ∣ lcmRange m k) (hlen : d * (2 * k - 1) < ps.length) :
    (k + 1) ^ (d + 1) ≤ (m - n) + k - 1 := by
  have hex : ∀ p, ∃ t, (p ∈ ps → 1 ≤ t ∧ t ≤ 2 * k - 1 ∧ p ∣ (m - n - k) + t) := by
    intro p
    cases Classical.em (p ∈ ps) with
    | inl hmem =>
      rcases (large_prime_le_D_add_k_sub_one hk hmn heq (hpr p hmem) (hdvd p hmem)).1 with
        ⟨t, ht1, htk, hpt⟩
      exact ⟨t, fun _ => ⟨ht1, htk, hpt⟩⟩
    | inr hnot =>
      exact ⟨1, fun h => False.elim (hnot h)⟩
  let f : Nat → Nat := fun p => Classical.choose (hex p)
  have hf_spec : ∀ p ∈ ps, 1 ≤ f p ∧ f p ≤ 2 * k - 1 ∧ p ∣ (m - n - k) + f p :=
    fun p hmem => Classical.choose_spec (hex p) hmem
  rcases list_pigeonhole ps f (2 * k - 1) d
    (fun p hmem => ⟨(hf_spec p hmem).1, (hf_spec p hmem).2.1⟩) hlen with
    ⟨t, ht1, htk, hcnt⟩
  let qs := ps.filter (fun p => decide (f p = t))
  have hqs_nd : NoDup qs := nodup_filter _ hnd
  have hqs_pr : ∀ p ∈ qs, IsPrime p := fun p hp => hpr p (List.mem_filter.mp hp).1
  have hqs_dvd : ∀ p ∈ qs, p ∣ (m - n - k) + t := by
    intro p hp
    have hmem := List.mem_filter.mp hp
    have hft : f p = t := of_decide_eq_true hmem.2
    rw [← hft]
    exact (hf_spec p hmem.1).2.2
  have hprod_dvd : listProd qs ∣ (m - n - k) + t :=
    listProd_dvd_of_pairwise_primes hqs_nd hqs_pr hqs_dvd
  have hprod_le : listProd qs ≤ (m - n - k) + t := Nat.le_of_dvd (by omega) hprod_dvd
  have hpow_le : (k + 1) ^ qs.length ≤ listProd qs :=
    pow_le_listProd (fun p hp => hgt p (List.mem_filter.mp hp).1)
  have hpow_mono : (k + 1) ^ (d + 1) ≤ (k + 1) ^ qs.length :=
    Nat.pow_le_pow_right (Nat.succ_pos k) hcnt
  have hbound : (m - n - k) + t ≤ (m - n) + k - 1 := by omega
  exact Nat.le_trans hpow_mono (Nat.le_trans hpow_le (Nat.le_trans hprod_le hbound))

/-! ## Section 9: Axiom Verification -/


end Erdos677SmallRelativeGap
