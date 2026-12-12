/-
  Erdős Problem #677 — Quantitative Valuation Spectrum of D = m - n
  and the Exact Ratio-GCD Master Law.

  Pure Lean 4.14.0 formalization (zero Mathlib, zero sorry, zero custom axioms,
  zero native_decide).
-/

namespace Erdos677ValuationSpectrumD

/-! ### 1. Basic Arithmetic & Primality -/

def isPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrime_pos {p : Nat} (hp : isPrime p) : 0 < p :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1

theorem isPrime_ge_two {p : Nat} (hp : isPrime p) : 2 ≤ p :=
  hp.1

theorem prime_dvd_mul {p a b : Nat} (hp : isPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  cases hp.2 (Nat.gcd p a) hg with
  | inr hpa =>
    left
    rw [← hpa]
    exact Nat.gcd_dvd_right p a
  | inl h1 =>
    right
    have hd1 : p ∣ b * p := Nat.dvd_mul_left p b
    have hd2 : p ∣ b * a := by rw [Nat.mul_comm]; exact h
    have hdg : p ∣ Nat.gcd (b * p) (b * a) := Nat.dvd_gcd hd1 hd2
    rw [Nat.gcd_mul_left, h1, Nat.mul_one] at hdg
    exact hdg

theorem prime_dvd_pow {p a r : Nat} (hp : isPrime p) (h : p ∣ a ^ r) : p ∣ a := by
  induction r with
  | zero =>
    simp only [Nat.pow_zero] at h
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) h
    have h2 : 2 ≤ p := hp.1
    omega
  | succ r ih =>
    rw [Nat.pow_succ] at h
    cases prime_dvd_mul hp h with
    | inl h1 => exact ih h1
    | inr h2 => exact h2

private theorem exists_prime_dvd_aux : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, isPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hprim : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hprim⟩, Nat.dvd_refl n⟩
    · have hnot : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        have hsearch : ∀ b : Nat, (∀ d : Nat, d < b → d ∣ n → d = 1 ∨ d = n) ∨
            (∃ d : Nat, d < b ∧ d ∣ n ∧ d ≠ 1 ∧ d ≠ n) := by
          intro b
          induction b with
          | zero =>
            left
            intro d hd
            omega
          | succ b ihb =>
            cases ihb with
            | inr hex =>
              right
              rcases hex with ⟨d, hdb, hdvd, h1, hn'⟩
              exact ⟨d, Nat.lt_succ_of_lt hdb, hdvd, h1, hn'⟩
            | inl hall =>
              by_cases hbd : b ∣ n
              · by_cases hb1 : b = 1
                · left
                  intro d hdb hdvd
                  cases Nat.lt_succ_iff_lt_or_eq.mp hdb with
                  | inl hlt => exact hall d hlt hdvd
                  | inr heq => subst heq; left; exact hb1
                · by_cases hbn : b = n
                  · left
                    intro d hdb hdvd
                    cases Nat.lt_succ_iff_lt_or_eq.mp hdb with
                    | inl hlt => exact hall d hlt hdvd
                    | inr heq => subst heq; right; exact hbn
                  · right
                    exact ⟨b, Nat.lt_succ_self b, hbd, hb1, hbn⟩
              · left
                intro d hdb hdvd
                cases Nat.lt_succ_iff_lt_or_eq.mp hdb with
                | inl hlt => exact hall d hlt hdvd
                | inr heq => subst heq; exact absurd hdvd hbd
        cases hsearch (n + 1) with
        | inl hall =>
          exfalso
          apply hprim
          intro d hdvd
          have hle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
          exact hall d (Nat.lt_succ_of_le hle) hdvd
        | inr hex =>
          rcases hex with ⟨d, _, hdvd, h1, hn'⟩
          exact ⟨d, hdvd, h1, hn'⟩
      rcases hnot with ⟨d, hdvd, hd1, hdn⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdge2 : 2 ≤ d := by omega
      have hdlt : d < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hdn
      rcases ih d hdlt hdge2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hdvd⟩

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p : Nat, isPrime p ∧ p ∣ n :=
  exists_prime_dvd_aux n hn

/-! ### 2. Exact p-adic Valuation `vp` -/

def vp (p x : Nat) : Nat :=
  if h : 2 ≤ p ∧ 0 < x ∧ p ∣ x then
    1 + vp p (x / p)
  else
    0
termination_by x
decreasing_by
  exact Nat.div_lt_self h.2.1 (Nat.lt_of_lt_of_le (by decide : 1 < 2) h.1)

theorem vp_of_not_dvd {p x : Nat} (h : ¬ p ∣ x) : vp p x = 0 := by
  unfold vp
  rw [dif_neg]
  intro hc
  exact h hc.2.2

theorem vp_one (p : Nat) : vp p 1 = 0 := by
  unfold vp
  rw [dif_neg]
  intro hc
  have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hc.2.2
  omega

theorem vp_mul_self {p x : Nat} (hp : 2 ≤ p) (hx : 0 < x) : vp p (p * x) = 1 + vp p x := by
  conv => lhs; unfold vp
  have hpos : 0 < p * x := Nat.mul_pos (by omega) hx
  have hdvd : p ∣ p * x := Nat.dvd_mul_right p x
  rw [dif_pos ⟨hp, hpos, hdvd⟩]
  rw [Nat.mul_div_cancel_left x (by omega : 0 < p)]

theorem pow_dvd_iff_le_vp {p x r : Nat} (hp : 2 ≤ p) (hx : 0 < x) :
    p ^ r ∣ x ↔ r ≤ vp p x := by
  induction r generalizing x with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_dvd, Nat.zero_le]
  | succ r ih =>
    constructor
    · intro h
      have h' : p * p ^ r ∣ x := by
        rw [Nat.pow_succ, Nat.mul_comm] at h
        exact h
      rcases h' with ⟨q, hq⟩
      have hq' : x = p * (p ^ r * q) := by
        rw [hq, Nat.mul_assoc]
      have hpx : 0 < p ^ r * q := by
        cases Nat.eq_zero_or_pos (p ^ r * q) with
        | inl hz => rw [hz, Nat.mul_zero] at hq'; omega
        | inr hp' => exact hp'
      rw [hq', vp_mul_self hp hpx]
      have hle : r ≤ vp p (p ^ r * q) := (ih hpx).mp (Nat.dvd_mul_right (p ^ r) q)
      omega
    · intro h
      have hpos_vp : 0 < vp p x := by omega
      have hdvd : p ∣ x := by
        apply Classical.byContradiction
        intro hnd
        rw [vp_of_not_dvd hnd] at hpos_vp
        omega
      rcases hdvd with ⟨q, hq⟩
      have hqpos : 0 < q := by
        cases Nat.eq_zero_or_pos q with
        | inl hz => rw [hz, Nat.mul_zero] at hq; omega
        | inr hp' => exact hp'
      rw [hq, vp_mul_self hp hqpos] at h
      have hr : r ≤ vp p q := by omega
      have hqr : p ^ r ∣ q := (ih hqpos).mpr hr
      rcases hqr with ⟨t, ht⟩
      rw [hq, ht, Nat.pow_succ, Nat.mul_comm (p ^ r) p, ← Nat.mul_assoc]
      exact Nat.dvd_mul_right (p * p ^ r) t

theorem vp_mul {p a b : Nat} (hp : isPrime p) (ha : 0 < a) (hb : 0 < b) :
    vp p (a * b) = vp p a + vp p b := by
  have hp2 : 2 ≤ p := hp.1
  have hab : 0 < a * b := Nat.mul_pos ha hb
  apply Nat.le_antisymm
  · apply Classical.byContradiction
    intro hgt
    have hge : vp p a + vp p b + 1 ≤ vp p (a * b) := by omega
    have hdvd : p ^ (vp p a + vp p b + 1) ∣ a * b := (pow_dvd_iff_le_vp hp2 hab).mpr hge
    have hda : p ^ vp p a ∣ a := (pow_dvd_iff_le_vp hp2 ha).mpr (Nat.le_refl _)
    have hdb : p ^ vp p b ∣ b := (pow_dvd_iff_le_vp hp2 hb).mpr (Nat.le_refl _)
    rcases hda with ⟨qa, hqa⟩
    rcases hdb with ⟨qb, hqb⟩
    have hqa_nd : ¬ p ∣ qa := by
      intro hpa
      rcases hpa with ⟨t, ht⟩
      have h1 : p ^ (vp p a + 1) ∣ a := ⟨t, by
        calc a = p ^ vp p a * qa := hqa
          _ = p ^ vp p a * (p * t) := by rw [ht]
          _ = (p ^ vp p a * p) * t := (Nat.mul_assoc _ _ _).symm
          _ = p ^ (vp p a + 1) * t := by rw [← Nat.pow_succ]⟩
      have h2 := (pow_dvd_iff_le_vp hp2 ha).mp h1
      omega
    have hqb_nd : ¬ p ∣ qb := by
      intro hpb
      rcases hpb with ⟨t, ht⟩
      have h1 : p ^ (vp p b + 1) ∣ b := ⟨t, by
        calc b = p ^ vp p b * qb := hqb
          _ = p ^ vp p b * (p * t) := by rw [ht]
          _ = (p ^ vp p b * p) * t := (Nat.mul_assoc _ _ _).symm
          _ = p ^ (vp p b + 1) * t := by rw [← Nat.pow_succ]⟩
      have h2 := (pow_dvd_iff_le_vp hp2 hb).mp h1
      omega
    have hpow_pos : 0 < p ^ (vp p a + vp p b) := Nat.pow_pos (isPrime_pos hp)
    have hrew : a * b = p ^ (vp p a + vp p b) * (qa * qb) := by
      calc a * b = (p ^ vp p a * qa) * (p ^ vp p b * qb) := by conv => lhs; rw [hqa, hqb]
        _ = (p ^ vp p a * p ^ vp p b) * (qa * qb) := by ac_rfl
        _ = p ^ (vp p a + vp p b) * (qa * qb) := by rw [← Nat.pow_add]
    rw [hrew, Nat.pow_succ] at hdvd
    have hp_qaqb : p ∣ qa * qb := by
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hEq : p ^ (vp p a + vp p b) * (qa * qb) = p ^ (vp p a + vp p b) * (p * t) := by
        rw [ht, Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left hpow_pos hEq
    cases prime_dvd_mul hp hp_qaqb with
    | inl h1 => exact hqa_nd h1
    | inr h2 => exact hqb_nd h2
  · have hda : p ^ vp p a ∣ a := (pow_dvd_iff_le_vp hp2 ha).mpr (Nat.le_refl _)
    have hdb : p ^ vp p b ∣ b := (pow_dvd_iff_le_vp hp2 hb).mpr (Nat.le_refl _)
    have hmul : p ^ (vp p a + vp p b) ∣ a * b := by
      rw [Nat.pow_add]
      exact Nat.mul_dvd_mul hda hdb
    exact (pow_dvd_iff_le_vp hp2 hab).mp hmul

theorem vp_pow {p r : Nat} (hp : isPrime p) : vp p (p ^ r) = r := by
  induction r with
  | zero => exact vp_one p
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    rw [vp_mul_self hp.1 (Nat.pow_pos (isPrime_pos hp)), ih]
    omega

theorem vp_le_of_dvd {p a b : Nat} (hp : 2 ≤ p) (hb : 0 < b) (h : a ∣ b) :
    vp p a ≤ vp p b := by
  cases Nat.eq_zero_or_pos a with
  | inl ha0 =>
    subst ha0
    rcases h with ⟨t, ht⟩
    simp at ht
    omega
  | inr hapos =>
    have hd : p ^ vp p a ∣ a := (pow_dvd_iff_le_vp hp hapos).mpr (Nat.le_refl _)
    exact (pow_dvd_iff_le_vp hp hb).mp (Nat.dvd_trans hd h)

theorem vp_gcd {p a b : Nat} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 < b) :
    vp p (Nat.gcd a b) = min (vp p a) (vp p b) := by
  have hgpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  apply Nat.le_antisymm
  · exact Nat.le_min.mpr ⟨vp_le_of_dvd hp ha (Nat.gcd_dvd_left a b),
      vp_le_of_dvd hp hb (Nat.gcd_dvd_right a b)⟩
  · have h1 : p ^ min (vp p a) (vp p b) ∣ a :=
      (pow_dvd_iff_le_vp hp ha).mpr (Nat.min_le_left _ _)
    have h2 : p ^ min (vp p a) (vp p b) ∣ b :=
      (pow_dvd_iff_le_vp hp hb).mpr (Nat.min_le_right _ _)
    exact (pow_dvd_iff_le_vp hp hgpos).mp (Nat.dvd_gcd h1 h2)

theorem vp_lcm {p a b : Nat} (hp : isPrime p) (ha : 0 < a) (hb : 0 < b) :
    vp p (Nat.lcm a b) = max (vp p a) (vp p b) := by
  have hgcd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hlcm_pos : 0 < Nat.lcm a b := by
    have hprod := Nat.gcd_mul_lcm a b
    have hab : 0 < a * b := Nat.mul_pos ha hb
    cases Nat.eq_zero_or_pos (Nat.lcm a b) with
    | inl hz => rw [hz, Nat.mul_zero] at hprod; omega
    | inr hp' => exact hp'
  have hprod := Nat.gcd_mul_lcm a b
  have hvp := congrArg (vp p) hprod
  rw [vp_mul hp hgcd_pos hlcm_pos, vp_mul hp ha hb, vp_gcd hp.1 ha hb] at hvp
  omega

theorem dvd_of_forall_vp_le : ∀ a b : Nat, 0 < a → 0 < b →
    (∀ p : Nat, isPrime p → vp p a ≤ vp p b) → a ∣ b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb hvp
    by_cases ha1 : a = 1
    · subst ha1; exact Nat.one_dvd b
    · have ha2 : 2 ≤ a := by omega
      rcases exists_prime_dvd ha2 with ⟨p, hp, hpa⟩
      have hpa_vp : 1 ≤ vp p a := (pow_dvd_iff_le_vp hp.1 ha).mp (by simpa using hpa)
      have hpb_vp : 1 ≤ vp p b := Nat.le_trans hpa_vp (hvp p hp)
      have hpb : p ∣ b := by
        simpa using (pow_dvd_iff_le_vp hp.1 hb).mpr hpb_vp
      rcases hpa with ⟨a', ha'⟩
      rcases hpb with ⟨b', hb'⟩
      have ha'pos : 0 < a' := by
        cases Nat.eq_zero_or_pos a' with
        | inl hz => rw [hz, Nat.mul_zero] at ha'; omega
        | inr hp' => exact hp'
      have hb'pos : 0 < b' := by
        cases Nat.eq_zero_or_pos b' with
        | inl hz => rw [hz, Nat.mul_zero] at hb'; omega
        | inr hp' => exact hp'
      have ha'lt : a' < a := by
        have hp2 : 2 ≤ p := hp.1
        calc a' < 2 * a' := by omega
          _ ≤ p * a' := Nat.mul_le_mul_right a' hp2
          _ = a := ha'.symm
      have hvp' : ∀ q : Nat, isPrime q → vp q a' ≤ vp q b' := by
        intro q hq
        have hqab := hvp q hq
        rw [ha', hb', vp_mul hq (isPrime_pos hp) ha'pos, vp_mul hq (isPrime_pos hp) hb'pos] at hqab
        omega
      have hdvd' : a' ∣ b' := ih a' ha'lt b' ha'pos hb'pos hvp'
      rw [ha', hb']
      exact Nat.mul_dvd_mul_left p hdvd'

/-! ### 3. Discrete Floor Logarithm `logFloor` -/

def logFloor (p n : Nat) : Nat :=
  if h : 2 ≤ p ∧ p ≤ n then
    1 + logFloor p (n / p)
  else
    0
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (Nat.lt_of_lt_of_le (by decide : 1 < 2) h.1)

theorem logFloor_zero (p : Nat) : logFloor p 0 = 0 := by
  unfold logFloor
  rw [dif_neg]
  omega

theorem le_logFloor_iff {p n r : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    r ≤ logFloor p n ↔ p ^ r ≤ n := by
  induction r generalizing n with
  | zero =>
    simp only [Nat.zero_le, Nat.pow_zero, true_iff]
    omega
  | succ r ih =>
    constructor
    · intro h
      have hpn : p ≤ n := by
        apply Classical.byContradiction
        intro hlt
        unfold logFloor at h
        rw [dif_neg (by omega)] at h
        omega
      unfold logFloor at h
      rw [dif_pos ⟨hp, hpn⟩] at h
      have hdiv_pos : 0 < n / p := Nat.lt_of_lt_of_le (by decide : 0 < 1) ((Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by omega))
      have hr : r ≤ logFloor p (n / p) := by omega
      have hpow : p ^ r ≤ n / p := (ih hdiv_pos).mp hr
      calc p ^ (r + 1) = p ^ r * p := Nat.pow_succ p r
        _ ≤ (n / p) * p := Nat.mul_le_mul_right p hpow
        _ ≤ n := Nat.div_mul_le_self n p
    · intro h
      have hpn : p ≤ n := by
        have h1 : p ^ 1 ≤ p ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        simp at h1
        omega
      unfold logFloor
      rw [dif_pos ⟨hp, hpn⟩]
      have hdiv_pos : 0 < n / p := Nat.lt_of_lt_of_le (by decide : 0 < 1) ((Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by omega))
      have hpow : p ^ r ≤ n / p := by
        rw [Nat.pow_succ] at h
        exact (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr h
      have hr : r ≤ logFloor p (n / p) := (ih hdiv_pos).mpr hpow
      omega

/-! ### 4. Consecutive-Block Product `blockProd`, LCM `blockLcm`, and Divisibility Count `countDiv` -/

def blockProd (x : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => blockProd x k * (x + k + 1)

def blockLcm (x : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.lcm (blockLcm x k) (x + k + 1)

def L0 (k : Nat) : Nat := blockLcm 0 k

def countDiv (d x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countDiv d x k + if d ∣ (x + k + 1) then 1 else 0

def sumCountDiv (p x k : Nat) : Nat → Nat
  | 0 => 0
  | E + 1 => sumCountDiv p x k E + countDiv (p ^ (E + 1)) x k

theorem blockProd_pos (x k : Nat) : 0 < blockProd x k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    unfold blockProd
    exact Nat.mul_pos ih (by omega)

theorem blockLcm_pos (x k : Nat) : 0 < blockLcm x k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    unfold blockLcm
    have hprod := Nat.gcd_mul_lcm (blockLcm x k) (x + k + 1)
    have hpos : 0 < blockLcm x k * (x + k + 1) := Nat.mul_pos ih (by omega)
    cases Nat.eq_zero_or_pos (Nat.lcm (blockLcm x k) (x + k + 1)) with
    | inl hz => rw [hz, Nat.mul_zero] at hprod; omega
    | inr hp => exact hp

theorem L0_pos (k : Nat) : 0 < L0 k := blockLcm_pos 0 k

theorem mem_dvd_blockLcm {x k i : Nat} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (x + i) ∣ blockLcm x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold blockLcm
    cases Nat.lt_or_eq_of_le hik with
    | inl hlt =>
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)
    | inr heq =>
      subst heq
      exact Nat.dvd_lcm_right _ _

theorem vp_blockLcm_ge {p x k i : Nat} (hp : isPrime p) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    vp p (x + i) ≤ vp p (blockLcm x k) :=
  vp_le_of_dvd hp.1 (blockLcm_pos x k) (mem_dvd_blockLcm hi1 hik)

theorem exists_mem_of_le_vp_blockLcm {p x k r : Nat} (hp : isPrime p)
    (hr1 : 1 ≤ r) (hre : r ≤ vp p (blockLcm x k)) :
    ∃ i : Nat, 1 ≤ i ∧ i ≤ k ∧ p ^ r ∣ (x + i) := by
  induction k with
  | zero =>
    unfold blockLcm at hre
    rw [vp_one] at hre
    omega
  | succ k ih =>
    unfold blockLcm at hre
    rw [vp_lcm hp (blockLcm_pos x k) (by omega)] at hre
    cases Nat.le_total (vp p (blockLcm x k)) (vp p (x + k + 1)) with
    | inl hle =>
      have hmax : max (vp p (blockLcm x k)) (vp p (x + k + 1)) = vp p (x + k + 1) :=
        Nat.max_eq_right hle
      rw [hmax] at hre
      exact ⟨k + 1, by omega, Nat.le_refl _, (pow_dvd_iff_le_vp hp.1 (by omega)).mpr hre⟩
    | inr hle =>
      have hmax : max (vp p (blockLcm x k)) (vp p (x + k + 1)) = vp p (blockLcm x k) :=
        Nat.max_eq_left hle
      rw [hmax] at hre
      rcases ih hre with ⟨i, hi1, hik, hdvd⟩
      exact ⟨i, hi1, Nat.le_succ_of_le hik, hdvd⟩

theorem vp_L0_eq_logFloor {p n : Nat} (hp : isPrime p) :
    vp p (L0 n) = logFloor p n := by
  cases n with
  | zero =>
    unfold L0 blockLcm
    rw [vp_one, logFloor_zero]
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    apply Nat.le_antisymm
    · cases Nat.eq_zero_or_pos (vp p (L0 (m + 1))) with
      | inl hz => rw [hz]; exact Nat.zero_le _
      | inr hpos =>
        rcases exists_mem_of_le_vp_blockLcm hp hpos (Nat.le_refl _) with ⟨i, hi1, him, hdvd⟩
        simp only [Nat.zero_add] at hdvd
        have hle : p ^ vp p (L0 (m + 1)) ≤ i := Nat.le_of_dvd (by omega) hdvd
        exact (le_logFloor_iff hp.1 hn).mpr (Nat.le_trans hle him)
    · have hpow_le : p ^ logFloor p (m + 1) ≤ m + 1 :=
        (le_logFloor_iff hp.1 hn).mp (Nat.le_refl _)
      have hpow_pos : 1 ≤ p ^ logFloor p (m + 1) := Nat.pow_pos (isPrime_pos hp)
      have hdvd : p ^ logFloor p (m + 1) ∣ L0 (m + 1) := by
        simpa using mem_dvd_blockLcm (x := 0) hpow_pos hpow_le
      have hvp := vp_le_of_dvd hp.1 (L0_pos (m + 1)) hdvd
      rw [vp_pow hp] at hvp
      exact hvp

/-! ### 5. Layer-Cake Identity for `vp p (blockProd x k)` -/

def sumInd (p t : Nat) : Nat → Nat
  | 0 => 0
  | E + 1 => sumInd p t E + if p ^ (E + 1) ∣ t then 1 else 0

theorem sumInd_eq_vp {p t E : Nat} (hp : 2 ≤ p) (ht : 0 < t) (hE : vp p t ≤ E) :
    sumInd p t E = vp p t := by
  induction E with
  | zero =>
    unfold sumInd
    omega
  | succ E ih =>
    unfold sumInd
    by_cases hlt : vp p t ≤ E
    · rw [ih hlt]
      have hnd : ¬ p ^ (E + 1) ∣ t := by
        intro hd
        have hle := (pow_dvd_iff_le_vp hp ht).mp hd
        omega
      rw [if_neg hnd]
      omega
    · have hd : p ^ (E + 1) ∣ t := (pow_dvd_iff_le_vp hp ht).mpr (by omega)
      rw [if_pos hd]
      have hfill : ∀ r : Nat, r ≤ vp p t → sumInd p t r = r := by
        intro r
        induction r with
        | zero => intro _; rfl
        | succ r ihr =>
          intro hr
          unfold sumInd
          have hdr : p ^ (r + 1) ∣ t := (pow_dvd_iff_le_vp hp ht).mpr hr
          rw [if_pos hdr, ihr (by omega)]
      rw [hfill E (by omega)]
      omega

theorem sumCountDiv_succ_k (p x k E : Nat) :
    sumCountDiv p x (k + 1) E = sumCountDiv p x k E + sumInd p (x + k + 1) E := by
  induction E with
  | zero => rfl
  | succ E ih =>
    change sumCountDiv p x (k + 1) E + countDiv (p ^ (E + 1)) x (k + 1) =
      (sumCountDiv p x k E + countDiv (p ^ (E + 1)) x k) +
      (sumInd p (x + k + 1) E + if p ^ (E + 1) ∣ (x + k + 1) then 1 else 0)
    have hcd : countDiv (p ^ (E + 1)) x (k + 1) =
        countDiv (p ^ (E + 1)) x k + if p ^ (E + 1) ∣ (x + k + 1) then 1 else 0 := rfl
    rw [ih, hcd]
    omega

theorem sumCountDiv_zero_k (p x E : Nat) : sumCountDiv p x 0 E = 0 := by
  induction E with
  | zero => rfl
  | succ E ih =>
    change sumCountDiv p x 0 E + countDiv (p ^ (E + 1)) x 0 = 0
    rw [ih]
    rfl

theorem vp_blockProd_eq_sumCountDiv {p x k E : Nat} (hp : isPrime p)
    (hE : vp p (blockLcm x k) ≤ E) :
    vp p (blockProd x k) = sumCountDiv p x k E := by
  induction k with
  | zero =>
    unfold blockProd
    rw [vp_one, sumCountDiv_zero_k]
  | succ k ih =>
    unfold blockProd
    rw [vp_mul hp (blockProd_pos x k) (by omega)]
    have hE_prev : vp p (blockLcm x k) ≤ E := by
      unfold blockLcm at hE
      rw [vp_lcm hp (blockLcm_pos x k) (by omega)] at hE
      omega
    have hE_last : vp p (x + k + 1) ≤ E := by
      unfold blockLcm at hE
      rw [vp_lcm hp (blockLcm_pos x k) (by omega)] at hE
      omega
    rw [ih hE_prev, sumCountDiv_succ_k, sumInd_eq_vp hp.1 (by omega) hE_last]

/-! ### 6. Exact Closed Form & Vanishing Theorems for `countDiv` -/

theorem div_le_div_of_le {a b d : Nat} (h : a ≤ b) : a / d ≤ b / d := by
  cases Nat.eq_zero_or_pos d with
  | inl hd0 => subst hd0; simp
  | inr hd =>
    exact (Nat.le_div_iff_mul_le hd).mpr (Nat.le_trans (Nat.div_mul_le_self a d) h)

theorem div_succ_eq {d a : Nat} (hd : 0 < d) :
    (a + 1) / d = a / d + if d ∣ (a + 1) then 1 else 0 := by
  have h1 : a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
  have hmod : a % d < d := Nat.mod_lt a hd
  by_cases hlast : a % d + 1 = d
  · have hrew : a + 1 = d * (a / d + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hdvd : d ∣ (a + 1) := ⟨a / d + 1, hrew⟩
    rw [if_pos hdvd, hrew, Nat.mul_div_cancel_left _ hd]
  · have hlt : a % d + 1 < d := by omega
    have hrew : a + 1 = d * (a / d) + (a % d + 1) := by omega
    have hnd : ¬ d ∣ (a + 1) := by
      intro ⟨q, hq⟩
      have hmod0 : (a + 1) % d = 0 := by rw [hq]; exact Nat.mul_mod_right d q
      have hmod1 : (a + 1) % d = a % d + 1 := by
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      omega
    rw [if_neg hnd, hrew, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt]

theorem countDiv_eq_div_sub {d x k : Nat} (hd : 0 < d) :
    countDiv d x k = (x + k) / d - x / d := by
  induction k with
  | zero =>
    unfold countDiv
    simp
  | succ k ih =>
    unfold countDiv
    rw [ih, show x + (k + 1) = (x + k) + 1 by omega, div_succ_eq hd]
    have hle : x / d ≤ (x + k) / d := div_le_div_of_le (by omega)
    omega

theorem countDiv_bounds {d x k : Nat} (hd : 0 < d) :
    k / d ≤ countDiv d x k ∧ countDiv d x k ≤ k / d + 1 := by
  rw [countDiv_eq_div_sub hd]
  have hx : x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
  have hk : k = d * (k / d) + k % d := (Nat.div_add_mod k d).symm
  have hxm : x % d < d := Nat.mod_lt x hd
  have hkm : k % d < d := Nat.mod_lt k hd
  have hsum : x + k = d * (x / d + k / d) + (x % d + k % d) := by
    rw [Nat.mul_add]; omega
  rw [hsum, Nat.mul_add_div hd]
  have hq_le : (x % d + k % d) / d ≤ 1 := by
    have hlt : x % d + k % d < 2 * d := by omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr (by omega))
  rw [Nat.add_assoc (x / d), Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left hq_le _⟩

/-- Exact Carry-Drop Bound: N_d(m) ≤ N_d(n) + 1 for EVERY d > 0. -/
theorem countDiv_diff_le_one {d m n k : Nat} (hd : 0 < d) :
    countDiv d m k ≤ countDiv d n k + 1 := by
  have hm := countDiv_bounds (d := d) (x := m) (k := k) hd
  have hn := countDiv_bounds (d := d) (x := n) (k := k) hd
  omega

/-- Exact Vanishing (Regime 1): d ∣ (m - n) implies N_d(m) = N_d(n). -/
theorem countDiv_eq_of_dvd_sub {d m n k : Nat} (hd : 0 < d) (hnm : n ≤ m) (hdvd : d ∣ (m - n)) :
    countDiv d m k = countDiv d n k := by
  rcases hdvd with ⟨q, hq⟩
  have hm : m = n + d * q := by omega
  rw [countDiv_eq_div_sub hd, countDiv_eq_div_sub hd, hm]
  have h1 : (n + d * q + k) / d = (n + k) / d + q := by
    rw [show n + d * q + k = d * q + (n + k) by omega, Nat.mul_add_div hd]
    omega
  have h2 : (n + d * q) / d = n / d + q := by
    rw [show n + d * q = d * q + n by omega, Nat.mul_add_div hd]
    omega
  rw [h1, h2]
  omega

/-- Exact Vanishing (k-Divisibility Refinement): d ∣ k implies N_d(x) = k / d (independent of x). -/
theorem countDiv_eq_of_dvd_k {d x k : Nat} (hd : 0 < d) (hdvd : d ∣ k) :
    countDiv d x k = k / d := by
  rcases hdvd with ⟨q, hq⟩
  rw [countDiv_eq_div_sub hd, hq, Nat.mul_div_cancel_left q hd]
  rw [show x + d * q = d * q + x by omega, Nat.mul_add_div hd]
  omega

theorem countDiv_eq_of_dvd_k_pair {d m n k : Nat} (hd : 0 < d) (hdvd : d ∣ k) :
    countDiv d m k = countDiv d n k := by
  rw [countDiv_eq_of_dvd_k hd hdvd, countDiv_eq_of_dvd_k hd hdvd]

/-- Exact Vanishing (Regime 2): k ≤ d and d ∣ (x + i) for some 1 ≤ i ≤ k implies N_d(x) = 1. -/
theorem countDiv_le_one_of_ge_k {d x k : Nat} (hd : 0 < d) (hkd : k ≤ d) :
    countDiv d x k ≤ 1 := by
  cases Nat.lt_or_eq_of_le hkd with
  | inl hlt =>
    have hb := countDiv_bounds (d := d) (x := x) (k := k) hd
    rw [Nat.div_eq_of_lt hlt] at hb
    omega
  | inr heq =>
    subst heq
    rw [countDiv_eq_of_dvd_k hd (Nat.dvd_refl k), Nat.div_self hd]
    exact Nat.le_refl 1

theorem countDiv_pos_of_exists_dvd {d x k i : Nat} (hi1 : 1 ≤ i) (hik : i ≤ k) (hdvd : d ∣ (x + i)) :
    1 ≤ countDiv d x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold countDiv
    cases Nat.lt_or_eq_of_le hik with
    | inl hlt =>
      have h1 := ih (by omega)
      omega
    | inr heq =>
      subst heq
      have hdvd' : d ∣ x + k + 1 := by
        rw [Nat.add_assoc]
        exact hdvd
      rw [if_pos hdvd']
      omega

theorem countDiv_eq_one_of_ge_k {p x k r : Nat} (hp : isPrime p)
    (hr1 : 1 ≤ r) (hre : r ≤ vp p (blockLcm x k)) (hkpr : k ≤ p ^ r) :
    countDiv (p ^ r) x k = 1 := by
  have hd : 0 < p ^ r := Nat.pow_pos (isPrime_pos hp)
  have hle := countDiv_le_one_of_ge_k (x := x) hd hkpr
  rcases exists_mem_of_le_vp_blockLcm hp hr1 hre with ⟨i, hi1, hik, hdvd⟩
  have hge := countDiv_pos_of_exists_dvd hi1 hik hdvd
  omega

/-! ### 7. Exact Per-Prime Valuation Bound on `E_p` -/

theorem sumCountDiv_diff_bound {p m n k E C : Nat} (hp : isPrime p) (hk : 1 ≤ k)
    (hEm : E ≤ vp p (blockLcm m k)) (hEn : E ≤ vp p (blockLcm n k))
    (hvanish : ∀ r : Nat, 1 ≤ r → r ≤ C → countDiv (p ^ r) m k = countDiv (p ^ r) n k) :
    sumCountDiv p m k E ≤ sumCountDiv p n k E + (logFloor p (k - 1) - C) := by
  have hstrong : ∀ e : Nat, e ≤ vp p (blockLcm m k) → e ≤ vp p (blockLcm n k) →
      sumCountDiv p m k e ≤ sumCountDiv p n k e + (min e (logFloor p (k - 1)) - C) := by
    intro e
    induction e with
    | zero =>
      intro _ _
      unfold sumCountDiv
      omega
    | succ e ih =>
      intro hem hen
      unfold sumCountDiv
      have ih' := ih (by omega) (by omega)
      have hpr_pos : 0 < p ^ (e + 1) := Nat.pow_pos (isPrime_pos hp)
      by_cases hleC : e + 1 ≤ C
      · have heq := hvanish (e + 1) (by omega) hleC
        rw [heq]
        omega
      · by_cases hleU : e + 1 ≤ logFloor p (k - 1)
        · have hdiff := countDiv_diff_le_one (m := m) (n := n) (k := k) hpr_pos
          omega
        · have hkpr : k ≤ p ^ (e + 1) := by
            cases Nat.eq_zero_or_pos (k - 1) with
            | inl hk1 =>
              have hk_eq : k = 1 := by omega
              rw [hk_eq]
              exact Nat.pow_pos (isPrime_pos hp)
            | inr hkpos =>
              have hnot : ¬ (p ^ (e + 1) ≤ k - 1) := by
                intro hle
                exact hleU ((le_logFloor_iff hp.1 hkpos).mpr hle)
              omega
          have hm1 := countDiv_eq_one_of_ge_k hp (by omega) hem hkpr
          have hn1 := countDiv_eq_one_of_ge_k hp (by omega) hen hkpr
          rw [hm1, hn1]
          omega
  have h := hstrong E hEm hEn
  have hmin : min E (logFloor p (k - 1)) - C ≤ logFloor p (k - 1) - C :=
    Nat.sub_le_sub_right (Nat.min_le_right _ _) C
  omega

/-- **Theorem 1 (Sharpened Exact Per-Prime Bound on E_p):**
    For any k ≥ 1, n ≤ m with D = m - n, and prime p with v_p(L_k(m)) = v_p(L_k(n)),
      v_p(P_k(m)) - v_p(P_k(n)) ≤ max(0, ⌊log_p(k - 1)⌋ - max(v_p(D), v_p(k))). -/
theorem per_prime_Ep_bound_sharp {p m n k : Nat} (hp : isPrime p) (hk : 1 ≤ k) (hnm : n ≤ m)
    (hlcm : vp p (blockLcm m k) = vp p (blockLcm n k)) :
    vp p (blockProd m k) ≤
      vp p (blockProd n k) + (logFloor p (k - 1) - max (vp p (m - n)) (vp p k)) := by
  let e := vp p (blockLcm m k)
  have hEm : vp p (blockLcm m k) ≤ e := Nat.le_refl e
  have hEn : vp p (blockLcm n k) ≤ e := by omega
  rw [vp_blockProd_eq_sumCountDiv hp hEm, vp_blockProd_eq_sumCountDiv hp hEn]
  apply sumCountDiv_diff_bound hp hk (Nat.le_refl e) (by omega)
  intro r hr1 hrC
  cases Nat.le_total (vp p (m - n)) (vp p k) with
  | inl hle =>
    rw [Nat.max_eq_right hle] at hrC
    have hdvd : p ^ r ∣ k := (pow_dvd_iff_le_vp hp.1 (by omega)).mpr hrC
    exact countDiv_eq_of_dvd_k_pair (Nat.pow_pos (isPrime_pos hp)) hdvd
  | inr hle =>
    rw [Nat.max_eq_left hle] at hrC
    cases Nat.eq_zero_or_pos (m - n) with
    | inl hz =>
      have hmeq : m = n := by omega
      subst hmeq; rfl
    | inr hDpos =>
      have hdvd : p ^ r ∣ (m - n) := (pow_dvd_iff_le_vp hp.1 hDpos).mpr hrC
      exact countDiv_eq_of_dvd_sub (Nat.pow_pos (isPrime_pos hp)) hnm hdvd

/-- Symmetric sharpened bound: v_p(P_k(n)) - v_p(P_k(m)) ≤ max(0, ⌊log_p(k - 1)⌋ - max(v_p(D), v_p(k))). -/
theorem per_prime_Ep_bound_sharp_symm {p m n k : Nat} (hp : isPrime p) (hk : 1 ≤ k) (hnm : n ≤ m)
    (hlcm : vp p (blockLcm m k) = vp p (blockLcm n k)) :
    vp p (blockProd n k) ≤
      vp p (blockProd m k) + (logFloor p (k - 1) - max (vp p (m - n)) (vp p k)) := by
  let e := vp p (blockLcm n k)
  have hEn : vp p (blockLcm n k) ≤ e := Nat.le_refl e
  have hEm : vp p (blockLcm m k) ≤ e := by omega
  rw [vp_blockProd_eq_sumCountDiv hp hEn, vp_blockProd_eq_sumCountDiv hp hEm]
  apply sumCountDiv_diff_bound hp hk (Nat.le_refl e) (by omega)
  intro r hr1 hrC
  symm
  cases Nat.le_total (vp p (m - n)) (vp p k) with
  | inl hle =>
    rw [Nat.max_eq_right hle] at hrC
    have hdvd : p ^ r ∣ k := (pow_dvd_iff_le_vp hp.1 (by omega)).mpr hrC
    exact countDiv_eq_of_dvd_k_pair (Nat.pow_pos (isPrime_pos hp)) hdvd
  | inr hle =>
    rw [Nat.max_eq_left hle] at hrC
    cases Nat.eq_zero_or_pos (m - n) with
    | inl hz =>
      have hmeq : m = n := by omega
      subst hmeq; rfl
    | inr hDpos =>
      have hdvd : p ^ r ∣ (m - n) := (pow_dvd_iff_le_vp hp.1 hDpos).mpr hrC
      exact countDiv_eq_of_dvd_sub (Nat.pow_pos (isPrime_pos hp)) hnm hdvd

/-- **Corollary 1 (Basic Per-Prime Valuation Bound):**
    v_p(P_k(m)) - v_p(P_k(n)) ≤ max(0, ⌊log_p(k - 1)⌋ - v_p(D)). -/
theorem per_prime_Ep_bound {p m n k : Nat} (hp : isPrime p) (hk : 1 ≤ k) (hnm : n ≤ m)
    (hlcm : vp p (blockLcm m k) = vp p (blockLcm n k)) :
    vp p (blockProd m k) ≤
      vp p (blockProd n k) + (logFloor p (k - 1) - vp p (m - n)) := by
  have h := per_prime_Ep_bound_sharp hp hk hnm hlcm
  have hle : logFloor p (k - 1) - max (vp p (m - n)) (vp p k) ≤
      logFloor p (k - 1) - vp p (m - n) :=
    Nat.sub_le_sub_left (Nat.le_max_left _ _) _
  omega

/-! ### 8. Exact Divisibility & Ratio-GCD Master Laws -/

/-- **Theorem 2 (Sharpened Exact Divisibility Master Law):**
    If L_k(m) = L_k(n) with n < m and k ≥ 1, then
      P_k(m) · gcd(lcm(D, k), L_{k-1}(0)) ∣ P_k(n) · L_{k-1}(0). -/
theorem exact_divisibility_master_sharp {m n k : Nat} (hk : 1 ≤ k) (hnm : n < m)
    (hlcm : blockLcm m k = blockLcm n k) :
    blockProd m k * Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1)) ∣
      blockProd n k * L0 (k - 1) := by
  have hDpos : 0 < m - n := by omega
  have hlcmDk_pos : 0 < Nat.lcm (m - n) k := by
    have hprod := Nat.gcd_mul_lcm (m - n) k
    have hmul : 0 < (m - n) * k := Nat.mul_pos hDpos (by omega)
    cases Nat.eq_zero_or_pos (Nat.lcm (m - n) k) with
    | inl hz => rw [hz, Nat.mul_zero] at hprod; omega
    | inr hp => exact hp
  have hgcd_pos : 0 < Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1)) :=
    Nat.gcd_pos_of_pos_right _ (L0_pos (k - 1))
  apply dvd_of_forall_vp_le _ _ (Nat.mul_pos (blockProd_pos m k) hgcd_pos)
    (Nat.mul_pos (blockProd_pos n k) (L0_pos (k - 1)))
  intro p hp
  rw [vp_mul hp (blockProd_pos m k) hgcd_pos, vp_mul hp (blockProd_pos n k) (L0_pos (k - 1))]
  rw [vp_gcd hp.1 hlcmDk_pos (L0_pos (k - 1)), vp_lcm hp hDpos (by omega), vp_L0_eq_logFloor hp]
  have hEp := per_prime_Ep_bound_sharp hp hk (Nat.le_of_lt hnm) (congrArg (vp p) hlcm)
  omega

/-- **Corollary 2 (Exact Divisibility Master Law):**
    P_k(m) · gcd(D, L_{k-1}(0)) ∣ P_k(n) · L_{k-1}(0). -/
theorem exact_divisibility_master {m n k : Nat} (hk : 1 ≤ k) (hnm : n < m)
    (hlcm : blockLcm m k = blockLcm n k) :
    blockProd m k * Nat.gcd (m - n) (L0 (k - 1)) ∣
      blockProd n k * L0 (k - 1) := by
  have h1 := exact_divisibility_master_sharp hk hnm hlcm
  have h2 : Nat.gcd (m - n) (L0 (k - 1)) ∣ Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1)) :=
    Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_left _ _))
      (Nat.gcd_dvd_right _ _)
  exact Nat.dvd_trans (Nat.mul_dvd_mul_left (blockProd m k) h2) h1

/-- Monotonicity of consecutive ratios: (m + k)^k · P_k(n) ≤ (n + k)^k · P_k(m) for n ≤ m. -/
theorem blockProd_ratio_ge_endpoint {m n k : Nat} (hnm : n ≤ m) :
    (m + k) ^ k * blockProd n k ≤ (n + k) ^ k * blockProd m k := by
  have hgen : ∀ j : Nat, j ≤ k → (m + k) ^ j * blockProd n j ≤ (n + k) ^ j * blockProd m j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [blockProd]
    | succ j ih =>
      intro hjk
      have ih' := ih (by omega)
      unfold blockProd
      rw [Nat.pow_succ, Nat.pow_succ]
      have hstep : (m + k) * (n + j + 1) ≤ (n + k) * (m + j + 1) := by
        have h1 : (m + k) * (n + j + 1) = m * n + m * (j + 1) + k * n + k * (j + 1) := by
          have ha : n + j + 1 = n + (j + 1) := by omega
          simp only [ha, Nat.add_mul, Nat.mul_add]
          ac_rfl
        have h2 : (n + k) * (m + j + 1) = m * n + n * (j + 1) + k * m + k * (j + 1) := by
          have ha : m + j + 1 = m + (j + 1) := by omega
          simp only [ha, Nat.add_mul, Nat.mul_add, Nat.mul_comm n m]
          ac_rfl
        have h3 : m * (j + 1) + k * n ≤ n * (j + 1) + k * m := by
          have hd : (m - n) * (j + 1) ≤ (m - n) * k := Nat.mul_le_mul_left (m - n) hjk
          rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib] at hd
          have hle1 : n * (j + 1) ≤ m * (j + 1) := Nat.mul_le_mul_right (j + 1) hnm
          have hle2 : n * k ≤ m * k := Nat.mul_le_mul_right k hnm
          rw [Nat.mul_comm k n, Nat.mul_comm k m]
          omega
        omega
      calc (m + k) ^ j * (m + k) * (blockProd n j * (n + j + 1))
          = ((m + k) ^ j * blockProd n j) * ((m + k) * (n + j + 1)) := by ac_rfl
        _ ≤ ((n + k) ^ j * blockProd m j) * ((n + k) * (m + j + 1)) :=
            Nat.mul_le_mul ih' hstep
        _ = (n + k) ^ j * (n + k) * (blockProd m j * (m + j + 1)) := by ac_rfl
  exact hgen k (Nat.le_refl k)

/-- **Theorem 3 (Sharpened Ratio-GCD Master Inequality):**
    For all k ≥ 1 and n < m with L_k(m) = L_k(n),
      (m + k)^k · gcd(lcm(D, k), L_{k-1}(0)) ≤ (n + k)^k · L_{k-1}(0). -/
theorem ratio_gcd_master_inequality_sharp {m n k : Nat} (hk : 1 ≤ k) (hnm : n < m)
    (hlcm : blockLcm m k = blockLcm n k) :
    (m + k) ^ k * Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1)) ≤
      (n + k) ^ k * L0 (k - 1) := by
  have hdvd := exact_divisibility_master_sharp hk hnm hlcm
  have hle_prod : blockProd m k * Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1)) ≤
      blockProd n k * L0 (k - 1) :=
    Nat.le_of_dvd (Nat.mul_pos (blockProd_pos n k) (L0_pos (k - 1))) hdvd
  have hmono := blockProd_ratio_ge_endpoint (k := k) (Nat.le_of_lt hnm)
  have hcomb :
      blockProd m k * blockProd n k *
        ((m + k) ^ k * Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1))) ≤
      blockProd m k * blockProd n k *
        ((n + k) ^ k * L0 (k - 1)) := by
    calc blockProd m k * blockProd n k *
            ((m + k) ^ k * Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1)))
        = ((m + k) ^ k * blockProd n k) *
            (blockProd m k * Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1))) := by ac_rfl
      _ ≤ ((n + k) ^ k * blockProd m k) *
            (blockProd n k * L0 (k - 1)) := Nat.mul_le_mul hmono hle_prod
      _ = blockProd m k * blockProd n k *
            ((n + k) ^ k * L0 (k - 1)) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos (blockProd_pos m k) (blockProd_pos n k))

/-- **Corollary 3 (Universal Ratio-GCD Master Inequality):**
    For all k ≥ 1 and n < m with L_k(m) = L_k(n),
      (m + k)^k · gcd(D, L_{k-1}(0)) ≤ (n + k)^k · L_{k-1}(0). -/
theorem ratio_gcd_master_inequality {m n k : Nat} (hk : 1 ≤ k) (hnm : n < m)
    (hlcm : blockLcm m k = blockLcm n k) :
    (m + k) ^ k * Nat.gcd (m - n) (L0 (k - 1)) ≤
      (n + k) ^ k * L0 (k - 1) := by
  have hsharp := ratio_gcd_master_inequality_sharp hk hnm hlcm
  have hgcd_le : Nat.gcd (m - n) (L0 (k - 1)) ≤ Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1)) := by
    have hpos : 0 < Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1)) :=
      Nat.gcd_pos_of_pos_right _ (L0_pos (k - 1))
    have hdvd : Nat.gcd (m - n) (L0 (k - 1)) ∣ Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1)) :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_left _ _))
        (Nat.gcd_dvd_right _ _)
    exact Nat.le_of_dvd hpos hdvd
  exact Nat.le_trans (Nat.mul_le_mul_left _ hgcd_le) hsharp

/-! ### 9. Immediate Unconditional Kills & Discrete-Gap Lower Bound -/

theorem pow_lt_pow_of_lt {a b k : Nat} (hk : 1 ≤ k) (hab : a < b) : a ^ k < b ^ k := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simpa using hab
    | succ k ih =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ (k + 1) * a ≤ b ^ (k + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt ih')
      have h2 : b ^ (k + 1) * a < b ^ (k + 1) * b :=
        Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos (by omega))
      exact Nat.lt_of_le_of_lt h1 h2

/-- **Theorem 4a (Immediate Kill of L_{k-1}(0) ∣ lcm(D, k)):** -/
theorem kill_L0_dvd_lcm_D_k {m n k : Nat} (hk : 1 ≤ k) (hnm : n < m)
    (hdvd : L0 (k - 1) ∣ Nat.lcm (m - n) k) :
    blockLcm m k ≠ blockLcm n k := by
  intro hlcm
  have hineq := ratio_gcd_master_inequality_sharp hk hnm hlcm
  have hgcd : Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1)) = L0 (k - 1) := by
    rw [Nat.gcd_comm]
    exact Nat.gcd_eq_left hdvd
  rw [hgcd, Nat.mul_comm ((m + k) ^ k), Nat.mul_comm ((n + k) ^ k)] at hineq
  have hpow_le : (m + k) ^ k ≤ (n + k) ^ k :=
    Nat.le_of_mul_le_mul_left hineq (L0_pos (k - 1))
  have hpow_lt : (n + k) ^ k < (m + k) ^ k := pow_lt_pow_of_lt hk (by omega)
  omega

/-- **Theorem 4b (Immediate Kill of L_{k-1}(0) ∣ D):** -/
theorem kill_L0_dvd_D {m n k : Nat} (hk : 1 ≤ k) (hnm : n < m)
    (hdvd : L0 (k - 1) ∣ (m - n)) :
    blockLcm m k ≠ blockLcm n k :=
  kill_L0_dvd_lcm_D_k hk hnm (Nat.dvd_trans hdvd (Nat.dvd_lcm_left _ _))

/-- **Corollary 4 (Unconditional Kills for k = 1 and k = 2):** -/
theorem kill_k_eq_1 {m n : Nat} (hnm : n < m) : blockLcm m 1 ≠ blockLcm n 1 :=
  kill_L0_dvd_D (by decide) hnm (Nat.one_dvd _)

theorem kill_k_eq_2 {m n : Nat} (hnm : n < m) : blockLcm m 2 ≠ blockLcm n 2 :=
  kill_L0_dvd_D (by decide) hnm (by unfold L0 blockLcm; exact Nat.one_dvd _)

/-- **Theorem 5 (Exact Product-Divisibility & Discrete-Gap Lower Bound):**
    Writing P_k(m)/P_k(n) = A/B in lowest terms (with g = gcd(P_k(m), P_k(n)),
    A = P_k(m)/g, B = P_k(n)/g), we have:
      A * B ∣ Q  where  Q = L_{k-1}(0) / gcd(lcm(D, k), L_{k-1}(0)).
    Since A > B ≥ 1, this forces B * (B + 1) ≤ A * B ≤ Q and
      P_k(m) * B ≥ P_k(n) * (B + 1). -/
theorem discrete_gap_product_dvd {m n k : Nat} (hk : 1 ≤ k) (hnm : n < m)
    (hlcm : blockLcm m k = blockLcm n k) :
    let g := Nat.gcd (blockProd m k) (blockProd n k)
    let A := blockProd m k / g
    let B := blockProd n k / g
    let Q := L0 (k - 1) / Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1))
    A * B ∣ Q ∧ B < A ∧ 0 < B := by
  intro g A B Q
  have hmpos : 0 < blockProd m k := blockProd_pos m k
  have hnpos : 0 < blockProd n k := blockProd_pos n k
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hmpos
  have hAg : g * A = blockProd m k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hBg : g * B = blockProd n k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hApos : 0 < A := by
    cases Nat.eq_zero_or_pos A with
    | inl hz => rw [hz, Nat.mul_zero] at hAg; omega
    | inr hp => exact hp
  have hBpos : 0 < B := by
    cases Nat.eq_zero_or_pos B with
    | inl hz => rw [hz, Nat.mul_zero] at hBg; omega
    | inr hp => exact hp
  have hDpos : 0 < m - n := by omega
  have hlcmDk_pos : 0 < Nat.lcm (m - n) k := by
    have hprod := Nat.gcd_mul_lcm (m - n) k
    have hmul : 0 < (m - n) * k := Nat.mul_pos hDpos (by omega)
    cases Nat.eq_zero_or_pos (Nat.lcm (m - n) k) with
    | inl hz => rw [hz, Nat.mul_zero] at hprod; omega
    | inr hp => exact hp
  have hGpos : 0 < Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1)) :=
    Nat.gcd_pos_of_pos_right _ (L0_pos (k - 1))
  have hGQ : Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1)) * Q = L0 (k - 1) :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hQpos : 0 < Q := by
    cases Nat.eq_zero_or_pos Q with
    | inl hz => rw [hz, Nat.mul_zero] at hGQ; have := L0_pos (k - 1); omega
    | inr hp => exact hp
  have hdvd : A * B ∣ Q := by
    apply dvd_of_forall_vp_le _ _ (Nat.mul_pos hApos hBpos) hQpos
    intro p hp
    rw [vp_mul hp hApos hBpos]
    have hvpA : vp p g + vp p A = vp p (blockProd m k) := by
      rw [← vp_mul hp hgpos hApos, hAg]
    have hvpB : vp p g + vp p B = vp p (blockProd n k) := by
      rw [← vp_mul hp hgpos hBpos, hBg]
    have hvpg : vp p g = min (vp p (blockProd m k)) (vp p (blockProd n k)) :=
      vp_gcd hp.1 hmpos hnpos
    have hvpQ : vp p (Nat.gcd (Nat.lcm (m - n) k) (L0 (k - 1))) + vp p Q = vp p (L0 (k - 1)) := by
      rw [← vp_mul hp hGpos hQpos, hGQ]
    rw [vp_gcd hp.1 hlcmDk_pos (L0_pos (k - 1)), vp_lcm hp hDpos (by omega),
        vp_L0_eq_logFloor hp] at hvpQ
    have h1 := per_prime_Ep_bound_sharp hp hk (Nat.le_of_lt hnm) (congrArg (vp p) hlcm)
    have h2 := per_prime_Ep_bound_sharp_symm hp hk (Nat.le_of_lt hnm) (congrArg (vp p) hlcm)
    omega
  have hP_lt : blockProd n k < blockProd m k := by
    have hgen : ∀ j : Nat, 1 ≤ j → blockProd n j < blockProd m j := by
      intro j
      induction j with
      | zero => intro h0; omega
      | succ j ih =>
        intro _
        unfold blockProd
        cases j with
        | zero =>
          simp only [blockProd, Nat.one_mul]
          omega
        | succ j =>
          have ih' := ih (by omega)
          have h1 : blockProd n (j + 1) * (n + (j + 1) + 1) ≤
              blockProd m (j + 1) * (n + (j + 1) + 1) :=
            Nat.mul_le_mul_right _ (Nat.le_of_lt ih')
          have h2 : blockProd m (j + 1) * (n + (j + 1) + 1) <
              blockProd m (j + 1) * (m + (j + 1) + 1) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (blockProd_pos m (j + 1))
          exact Nat.lt_of_le_of_lt h1 h2
    exact hgen k hk
  have hBA : B < A := by
    apply Classical.byContradiction
    intro hle
    have hAB : A ≤ B := by omega
    have hmul : g * A ≤ g * B := Nat.mul_le_mul_left g hAB
    rw [hAg, hBg] at hmul
    omega
  exact ⟨hdvd, hBA, hBpos⟩

/-- **Theorem 6 (Regime Kill by gcd(D, L_{k-1}(0))):**
    Any solution with m ≤ M and M < gcd(D, L_{k-1}(0)) is immediately impossible
    (since gcd(D, L_{k-1}(0)) ≤ D < m ≤ M). -/
theorem kill_of_m_le_gcd_D_L0 {m n k M : Nat} (hnm : n < m)
    (hmM : m ≤ M) (hMlt : M < Nat.gcd (m - n) (L0 (k - 1))) :
    False := by
  have hDpos : 0 < m - n := by omega
  have hle : Nat.gcd (m - n) (L0 (k - 1)) ≤ m - n :=
    Nat.le_of_dvd hDpos (Nat.gcd_dvd_left _ _)
  omega

end Erdos677ValuationSpectrumD

