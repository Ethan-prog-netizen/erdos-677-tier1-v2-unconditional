/-
  Erdős Problem #677 — Complete CRT-Adversary Elimination Theorem
  ================================================================
  Pure Lean 4.14.0 (Init-only, zero Mathlib dependency, zero `sorry`,
  zero custom `axiom`, zero `native_decide`).

  Target problem:
    For all integers k ≥ 1 and m ≥ n + k (here proved for all m > n ≥ 0
    under the CRT-adversary divisibility hypotheses),
      L_k(m) := lcm(m+1, ..., m+k) ≠ lcm(n+1, ..., n+k) =: L_k(n).

  Main Results Formalized:
    1. `vp_peak_unique` :
         For any d ≥ k, at most one index i ∈ {1, ..., k} satisfies d ∣ (n + i).
    2. `vp_prodBlock_eq_sum_countDiv` :
         v_p(∏_{i=1}^k (n + i)) = ∑_{s=1}^{E} #{1 ≤ i ≤ k : p^s ∣ (n + i)}
         for any E ≥ v_p(L_k(n)).
    3. `vp_prodBlock_eq_of_local_cond` (Local p-adic Conservation Theorem) :
         If L_k(m) = L_k(n) and for every s ≥ 1 with p^s < k we have
         p^s ∣ k ∨ p^s ∣ (m - n) ∨ s > v_p(L_k(n)), then
         v_p(∏_{i=1}^k (m + i)) = v_p(∏_{i=1}^k (n + i)).
    4. `lcmBlock_ne_of_sharpModulus_dvd_diff` (Ultimate Sharp Theorem B*) :
         If M*_k ∣ (m - n), where
           M*_k := lcm { q ∈ {1, ..., k-1} : q is a prime power and ¬(q ∣ k) },
         then L_k(m) ≠ L_k(n) for ALL k ≥ 1 and ALL m > n ≥ 0.
    5. `lcmBlock_ne_of_lcmBlock_pred_dvd_diff` (Sharpened Theorem B+) :
         If L_{k-1}(0) ∣ (m - n), then L_k(m) ≠ L_k(n).
    6. `lcmBlock_ne_of_lcmBlock_zero_dvd_diff` (Theorem B, CRT Adversary Killed) :
         If L_k(0) ∣ (m - n), then L_k(m) ≠ L_k(n).
    7. `lcm_eq_false_of_smooth_lcm_dvd_diff` (Theorem A) :
         If L_k(n)_{≤ k} ∣ (m - n), then L_k(m) ≠ L_k(n).
    8. Immediate unconditional corollaries for k = 1, k = 2 (all m > n),
       k = 3 (2 ∣ m - n), k = 4 (3 ∣ m - n), and k = 6 (20 ∣ m - n).
-/

namespace Erdos677CRTAdversary

/-! ## Section 1: Basic Divisibility, Primality, and p-adic Valuation -/

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem dvd_add_left_iff {d a b : Nat} (h : d ∣ b) : d ∣ a + b ↔ d ∣ a := by
  constructor
  · intro hab
    rcases hab with ⟨q, hq⟩
    rcases h with ⟨r, hr⟩
    refine ⟨q - r, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  · intro ha
    exact Nat.dvd_add ha h

theorem dvd_of_gcd_one_dvd_mul {x a b : Nat} (hcop : Nat.gcd x a = 1) (h : x ∣ a * b) : x ∣ b := by
  have h1 : x ∣ x * b := Nat.dvd_mul_right x b
  have h2 : x ∣ Nat.gcd (x * b) (a * b) := Nat.dvd_gcd h1 h
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2
  exact h2

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hg with h1 | hp_eq
  · right
    exact dvd_of_gcd_one_dvd_mul h1 h
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

theorem prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp at h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

theorem gcd_prime_pow_eq_one {p a s : Nat} (hp : IsPrime p) (hna : ¬ p ∣ a) :
    Nat.gcd (p ^ s) a = 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hcop_p : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
      · exact h1
      · exfalso; apply hna; rw [← h2]; exact Nat.gcd_dvd_right p a
    -- Any divisor d = gcd(p^(s+1), a) divides p^(s+1) and a.
    -- If d ≥ 2, pick prime q ∣ d; then q ∣ p^(s+1) so q ∣ p so q = p, hence p ∣ a, contradiction!
    -- Even simpler: prove gcd(x*y, a) = 1 when gcd(x, a) = 1 and gcd(y, a) = 1!
    let g := Nat.gcd (p ^ (s + 1)) a
    have hg1 : g ∣ p ^ s * p := by rw [← Nat.pow_succ]; exact Nat.gcd_dvd_left _ _
    have hga : g ∣ a := Nat.gcd_dvd_right _ _
    have hg_cop_p : Nat.gcd p g = 1 := by
      rcases hp.2 (Nat.gcd p g) (Nat.gcd_dvd_left p g) with h1 | h2
      · exact h1
      · exfalso; apply hna
        have hpg : p ∣ g := by rw [← h2]; exact Nat.gcd_dvd_right p g
        exact Nat.dvd_trans hpg hga
    have hg_dvd_ps : g ∣ p ^ s := by
      have hcomm : g ∣ p * p ^ s := by rw [Nat.mul_comm]; exact hg1
      have hcop_gp : Nat.gcd g p = 1 := by rw [Nat.gcd_comm]; exact hg_cop_p
      exact dvd_of_gcd_one_dvd_mul hcop_gp hcomm
    have hg_dvd_one : g ∣ 1 := by
      rw [← ih]
      exact Nat.dvd_gcd hg_dvd_ps hga
    exact Nat.dvd_one.mp hg_dvd_one

theorem prime_pow_dvd_mul_of_not_dvd {p a b s : Nat} (hp : IsPrime p)
    (hna : ¬ p ∣ a) (h : p ^ s ∣ a * b) : p ^ s ∣ b :=
  dvd_of_gcd_one_dvd_mul (gcd_prime_pow_eq_one hp hna) h

theorem lcm_mul_left_eq {p a' b' : Nat} (hp0 : p > 0) (ha'0 : a' > 0) :
    Nat.lcm (p * a') (p * b') = p * Nat.lcm a' b' := by
  have h1 : Nat.gcd (p * a') (p * b') * Nat.lcm (p * a') (p * b') = (p * a') * (p * b') :=
    Nat.gcd_mul_lcm _ _
  have h2 : Nat.gcd (p * a') (p * b') = p * Nat.gcd a' b' := Nat.gcd_mul_left p a' b'
  have h3 : Nat.gcd a' b' * Nat.lcm a' b' = a' * b' := Nat.gcd_mul_lcm _ _
  have hg0 : p * Nat.gcd a' b' > 0 :=
    Nat.mul_pos hp0 (Nat.gcd_pos_of_pos_left b' ha'0)
  have h4 : (p * Nat.gcd a' b') * Nat.lcm (p * a') (p * b') =
            (p * Nat.gcd a' b') * (p * Nat.lcm a' b') := by
    rw [← h2, h1]
    calc (p * a') * (p * b') = p * p * (a' * b') := by ac_rfl
      _ = p * p * (Nat.gcd a' b' * Nat.lcm a' b') := by rw [← h3]
      _ = (p * Nat.gcd a' b') * (p * Nat.lcm a' b') := by ac_rfl
      _ = Nat.gcd (p * a') (p * b') * (p * Nat.lcm a' b') := by rw [← h2]
  exact Nat.eq_of_mul_eq_mul_left hg0 h4

theorem prime_pow_dvd_lcm_iff {p a b s : Nat} (hp : IsPrime p) (ha : a > 0) (hb : b > 0) :
    p ^ s ∣ Nat.lcm a b ↔ p ^ s ∣ a ∨ p ^ s ∣ b := by
  constructor
  · intro h
    induction s generalizing a b with
    | zero => left; simp
    | succ s ih =>
      have hp_dvd_lcm : p ∣ Nat.lcm a b := Nat.dvd_trans (by
        rw [Nat.pow_succ]
        exact Nat.dvd_mul_left p (p ^ s)) h
      have hmul : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
      have h_lcm_dvd_ab : Nat.lcm a b ∣ a * b := by
        rw [← hmul]
        exact Nat.dvd_mul_left _ _
      have hp_dvd_ab : p ∣ a * b := Nat.dvd_trans hp_dvd_lcm h_lcm_dvd_ab
      rcases prime_dvd_mul hp hp_dvd_ab with hpa | hpb
      · by_cases hpb' : p ∣ b
        · rcases hpa with ⟨a', ha'⟩
          rcases hpb' with ⟨b', hb'⟩
          have hp0 : p > 0 := by have := hp.1; omega
          have ha'0 : a' > 0 := by
            rcases Nat.eq_zero_or_pos a' with rfl | hpos
            · simp at ha'; omega
            · exact hpos
          have hb'0 : b' > 0 := by
            rcases Nat.eq_zero_or_pos b' with rfl | hpos
            · simp at hb'; omega
            · exact hpos
          rw [ha', hb', lcm_mul_left_eq hp0 ha'0, Nat.pow_succ'] at h
          have hs : p ^ s ∣ Nat.lcm a' b' := Nat.dvd_of_mul_dvd_mul_left hp0 h
          rcases ih ha'0 hb'0 hs with hsa | hsb
          · left; rw [ha', Nat.pow_succ']; exact Nat.mul_dvd_mul_left p hsa
          · right; rw [hb', Nat.pow_succ']; exact Nat.mul_dvd_mul_left p hsb
        · left
          have h_ab : p ^ (s + 1) ∣ b * a := by
            rw [Nat.mul_comm]
            exact Nat.dvd_trans h h_lcm_dvd_ab
          exact prime_pow_dvd_mul_of_not_dvd hp hpb' h_ab
      · by_cases hpa' : p ∣ a
        · rcases hpa' with ⟨a', ha'⟩
          rcases hpb with ⟨b', hb'⟩
          have hp0 : p > 0 := by have := hp.1; omega
          have ha'0 : a' > 0 := by
            rcases Nat.eq_zero_or_pos a' with rfl | hpos
            · simp at ha'; omega
            · exact hpos
          have hb'0 : b' > 0 := by
            rcases Nat.eq_zero_or_pos b' with rfl | hpos
            · simp at hb'; omega
            · exact hpos
          rw [ha', hb', lcm_mul_left_eq hp0 ha'0, Nat.pow_succ'] at h
          have hs : p ^ s ∣ Nat.lcm a' b' := Nat.dvd_of_mul_dvd_mul_left hp0 h
          rcases ih ha'0 hb'0 hs with hsa | hsb
          · left; rw [ha', Nat.pow_succ']; exact Nat.mul_dvd_mul_left p hsa
          · right; rw [hb', Nat.pow_succ']; exact Nat.mul_dvd_mul_left p hsb
        · right
          exact prime_pow_dvd_mul_of_not_dvd hp hpa' (Nat.dvd_trans h h_lcm_dvd_ab)
  · intro h
    rcases h with ha' | hb'
    · exact Nat.dvd_trans ha' (Nat.dvd_lcm_left a b)
    · exact Nat.dvd_trans hb' (Nat.dvd_lcm_right a b)

/-- Structurally recursive p-adic valuation using fuel. -/
def vpAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x =>
    if p ≥ 2 ∧ x > 0 ∧ p ∣ x then
      1 + vpAux p fuel (x / p)
    else
      0

def vp (p x : Nat) : Nat := vpAux p x x

theorem div_pos_of_dvd {p x : Nat} (hx : x > 0) (hdvd : p ∣ x) : x / p > 0 := by
  rcases hdvd with ⟨q, hq⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simp at hq; omega
  · rw [hq, Nat.mul_div_cancel_left q hp0]
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp at hq; omega
    · exact hq0

theorem pow_vp_dvd {p x : Nat} (hp : p ≥ 2) (hx : x > 0) : p ^ vp p x ∣ x := by
  suffices ∀ fuel x, x ≤ fuel → x > 0 → p ^ vpAux p fuel x ∣ x from
    this x x (Nat.le_refl x) hx
  intro fuel
  induction fuel with
  | zero => intro x h1 h2; omega
  | succ f ih =>
    intro x hle hx0
    simp only [vpAux, hp, hx0, true_and]
    split
    · rename_i hdvd
      have hlt : x / p < x := Nat.div_lt_self hx0 (by omega)
      have hdiv_pos : x / p > 0 := div_pos_of_dvd hx0 hdvd
      have ih_res := ih (x / p) (by omega) hdiv_pos
      have hmul : (x / p) * p = x := Nat.div_mul_cancel hdvd
      have hstep : p ^ (1 + vpAux p f (x / p)) = p ^ vpAux p f (x / p) * p := by
        rw [Nat.add_comm, Nat.pow_succ]
      rw [hstep]
      have hres := Nat.mul_dvd_mul_right ih_res p
      rwa [hmul] at hres
    · simp

theorem not_pow_vp_succ_dvd {p x : Nat} (hp : p ≥ 2) (hx : x > 0) : ¬ (p ^ (vp p x + 1) ∣ x) := by
  suffices ∀ fuel x, x ≤ fuel → x > 0 → ¬ (p ^ (vpAux p fuel x + 1) ∣ x) from
    this x x (Nat.le_refl x) hx
  intro fuel
  induction fuel with
  | zero => intro x h1 h2; omega
  | succ f ih =>
    intro x hle hx0
    simp only [vpAux, hp, hx0, true_and]
    split
    · rename_i hdvd
      have hlt : x / p < x := Nat.div_lt_self hx0 (by omega)
      have hdiv_pos : x / p > 0 := div_pos_of_dvd hx0 hdvd
      have ih_res := ih (x / p) (by omega) hdiv_pos
      intro hcontra
      apply ih_res
      have hmul : p * (x / p) = x := Nat.mul_div_cancel' hdvd
      have hpow : p ^ (1 + vpAux p f (x / p) + 1) = p * p ^ (vpAux p f (x / p) + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1, Nat.pow_succ']
      rw [hpow] at hcontra
      have hcontra' : p * p ^ (vpAux p f (x / p) + 1) ∣ p * (x / p) := by
        rwa [hmul]
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) hcontra'
    · rename_i hndvd
      simpa using hndvd

theorem pow_dvd_iff_le_vp {p x s : Nat} (hp : p ≥ 2) (hx : x > 0) :
    p ^ s ∣ x ↔ s ≤ vp p x := by
  constructor
  · intro h
    by_cases hle : s ≤ vp p x
    · exact hle
    · exfalso
      have hge : vp p x + 1 ≤ s := by omega
      have h1 : p ^ (vp p x + 1) ∣ p ^ s := Nat.pow_dvd_pow p hge
      exact not_pow_vp_succ_dvd hp hx (Nat.dvd_trans h1 h)
  · intro hle
    exact Nat.dvd_trans (Nat.pow_dvd_pow p hle) (pow_vp_dvd hp hx)

theorem vp_eq_of_dvd_of_not_dvd {p x e : Nat} (hp : p ≥ 2) (hx : x > 0)
    (h1 : p ^ e ∣ x) (h2 : ¬ (p ^ (e + 1) ∣ x)) : vp p x = e := by
  have hle1 : e ≤ vp p x := (pow_dvd_iff_le_vp hp hx).mp h1
  have hle2 : ¬ (e + 1 ≤ vp p x) := fun h => h2 ((pow_dvd_iff_le_vp hp hx).mpr h)
  omega

theorem vp_one {p : Nat} (hp : p ≥ 2) : vp p 1 = 0 := by
  apply vp_eq_of_dvd_of_not_dvd hp (by decide)
  · simp
  · intro h
    have : p ≤ 1 := Nat.le_of_dvd (by decide) (by simpa using h)
    omega

theorem vp_mul {p a b : Nat} (hp : IsPrime p) (ha : a > 0) (hb : b > 0) :
    vp p (a * b) = vp p a + vp p b := by
  have hp2 := hp.1
  have hab : a * b > 0 := Nat.mul_pos ha hb
  apply vp_eq_of_dvd_of_not_dvd hp2 hab
  · rw [Nat.pow_add]
    exact Nat.mul_dvd_mul (pow_vp_dvd hp2 ha) (pow_vp_dvd hp2 hb)
  · intro h
    let va := vp p a
    let vb := vp p b
    have hva : p ^ va ∣ a := pow_vp_dvd hp2 ha
    have hvb : p ^ vb ∣ b := pow_vp_dvd hp2 hb
    have hna_succ : ¬ (p ^ (va + 1) ∣ a) := not_pow_vp_succ_dvd hp2 ha
    have hnb_succ : ¬ (p ^ (vb + 1) ∣ b) := not_pow_vp_succ_dvd hp2 hb
    rcases hva with ⟨a', ha'⟩
    rcases hvb with ⟨b', hb'⟩
    have hna' : ¬ (p ∣ a') := by
      intro hd
      apply hna_succ
      rw [ha', Nat.pow_succ]
      exact Nat.mul_dvd_mul_left (p ^ va) hd
    have hnb' : ¬ (p ∣ b') := by
      intro hd
      apply hnb_succ
      rw [hb', Nat.pow_succ]
      exact Nat.mul_dvd_mul_left (p ^ vb) hd
    have hp_pow_pos : p ^ (va + vb) > 0 := Nat.pow_pos (by omega)
    have hrew : a * b = p ^ (va + vb) * (a' * b') := by
      rw [ha', hb', Nat.pow_add]
      ac_rfl
    have h' : p ^ (va + vb) * p ∣ p ^ (va + vb) * (a' * b') := by
      rw [← Nat.pow_succ, ← hrew]
      exact h
    have hp_dvd : p ∣ a' * b' := Nat.dvd_of_mul_dvd_mul_left hp_pow_pos h'
    rcases prime_dvd_mul hp hp_dvd with h1 | h2
    · exact hna' h1
    · exact hnb' h2

theorem exists_prime_dvd {n : Nat} (hn : n ≥ 2) : ∃ p, IsPrime p ∧ p ∣ n := by
  suffices ∀ m, m ≥ 2 → ∀ n, n ≤ m → n ≥ 2 → ∃ p, IsPrime p ∧ p ∣ n from
    this n hn n (Nat.le_refl n) hn
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro hm n hle hn2
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · unfold IsPrime at hp
      have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n :=
        Classical.byContradiction fun hnone => by
          apply hp
          refine ⟨hn2, fun d hd => ?_⟩
          by_cases h1 : d = 1
          · left; exact h1
          · by_cases h2 : d = n
            · right; exact h2
            · exfalso; exact hnone ⟨d, hd, h1, h2⟩
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hd_pos : d > 0 := Nat.pos_of_dvd_of_pos hd (by omega)
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hd2 : d ≥ 2 := by omega
      have hm2 : m ≥ 2 := by omega
      rcases ih hm2 d (by omega) hd2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hd⟩

/-- Unique factorization equality criterion: positive integers with identical
    p-adic valuations at all primes are equal. -/
theorem eq_of_vp_eq {a b : Nat} (ha : a > 0) (hb : b > 0)
    (hvp : ∀ p, IsPrime p → vp p a = vp p b) : a = b := by
  suffices ∀ m a b, a + b ≤ m → a > 0 → b > 0 →
      (∀ p, IsPrime p → vp p a = vp p b) → a = b from
    this (a + b) a b (Nat.le_refl _) ha hb hvp
  intro m
  induction m with
  | zero => intro a b h ha'; omega
  | succ m ih =>
    intro a b hle ha0 hb0 hvp'
    by_cases ha1 : a = 1
    · subst ha1
      by_cases hb1 : b = 1
      · exact hb1.symm
      · exfalso
        have hb2 : b ≥ 2 := by omega
        rcases exists_prime_dvd hb2 with ⟨p, hp, hpb⟩
        have h1 : vp p 1 = 0 := vp_one hp.1
        have h2 : 1 ≤ vp p b := (pow_dvd_iff_le_vp hp.1 hb0).mp (by simpa using hpb)
        have heq := hvp' p hp
        omega
    · have ha2 : a ≥ 2 := by omega
      rcases exists_prime_dvd ha2 with ⟨p, hp, hpa⟩
      have h1 : 1 ≤ vp p a := (pow_dvd_iff_le_vp hp.1 ha0).mp (by simpa using hpa)
      have h2 : 1 ≤ vp p b := by rw [← hvp' p hp]; exact h1
      have hpb : p ∣ b := by
        simpa using (pow_dvd_iff_le_vp hp.1 hb0).mpr h2
      rcases hpa with ⟨a', ha'⟩
      rcases hpb with ⟨b', hb'⟩
      have hp0 : p > 0 := by have := hp.1; omega
      have ha'0 : a' > 0 := by
        rcases Nat.eq_zero_or_pos a' with rfl | hpos
        · simp at ha'; omega
        · exact hpos
      have hb'0 : b' > 0 := by
        rcases Nat.eq_zero_or_pos b' with rfl | hpos
        · simp at hb'; omega
        · exact hpos
      have ha'lt : a' < a := by
        rw [ha']
        have := hp.1
        calc a' = 1 * a' := (Nat.one_mul a').symm
          _ < p * a' := Nat.mul_lt_mul_of_pos_right (by omega) ha'0
      have hb'lt : b' < b := by
        rw [hb']
        have := hp.1
        calc b' = 1 * b' := (Nat.one_mul b').symm
          _ < p * b' := Nat.mul_lt_mul_of_pos_right (by omega) hb'0
      have hvp_sub : ∀ q, IsPrime q → vp q a' = vp q b' := by
        intro q hq
        have hqa : vp q a = vp q p + vp q a' := by rw [ha']; exact vp_mul hq hp0 ha'0
        have hqb : vp q b = vp q p + vp q b' := by rw [hb']; exact vp_mul hq hp0 hb'0
        have heq := hvp' q hq
        omega
      have hab' : a' = b' := ih a' b' (by omega) ha'0 hb'0 hvp_sub
      rw [ha', hb', hab']

/-! ## Section 2: Blocks `lcmBlock`, `prodBlock`, and `countDiv` -/

/-- L_k(n) := lcm(n+1, ..., n+k). -/
def lcmBlock (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.lcm (lcmBlock n k) (n + k + 1)

/-- P_k(n) := ∏_{i=1}^k (n + i). -/
def prodBlock (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prodBlock n k * (n + k + 1)

/-- Number of indices i ∈ {1, ..., k} such that d ∣ (n + i). -/
def countDiv (d n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countDiv d n k + (if d ∣ n + k + 1 then 1 else 0)

/-- Sum ∑_{s=1}^{E} f(s). -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | E + 1 => sumRange f E + f (E + 1)

theorem lcmBlock_pos (n k : Nat) : lcmBlock n k > 0 := by
  induction k with
  | zero => simp [lcmBlock]
  | succ k ih =>
    simp only [lcmBlock]
    have hmul := Nat.gcd_mul_lcm (lcmBlock n k) (n + k + 1)
    have hpos : lcmBlock n k * (n + k + 1) > 0 := Nat.mul_pos ih (Nat.succ_pos _)
    rcases Nat.eq_zero_or_pos (Nat.lcm (lcmBlock n k) (n + k + 1)) with h0 | hgt
    · rw [h0, Nat.mul_zero] at hmul
      omega
    · exact hgt

theorem prodBlock_pos (n k : Nat) : prodBlock n k > 0 := by
  induction k with
  | zero => simp [prodBlock]
  | succ k ih => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem prodBlock_strict_mono {n m k : Nat} (hk : k ≥ 1) (hnm : n < m) :
    prodBlock n k < prodBlock m k := by
  cases k with
  | zero => omega
  | succ k' =>
    clear hk
    induction k' with
    | zero =>
      simp [prodBlock]
      omega
    | succ k'' ih =>
      simp only [prodBlock]
      have h1 : prodBlock n (k'' + 1) < prodBlock m (k'' + 1) := ih
      have h2 : n + (k'' + 1) + 1 < m + (k'' + 1) + 1 := by omega
      have hpos : prodBlock m (k'' + 1) > 0 := prodBlock_pos m (k'' + 1)
      have hpos2 : n + (k'' + 1) + 1 > 0 := Nat.succ_pos _
      calc prodBlock n (k'' + 1) * (n + (k'' + 1) + 1)
          < prodBlock m (k'' + 1) * (n + (k'' + 1) + 1) :=
            Nat.mul_lt_mul_of_pos_right h1 hpos2
        _ < prodBlock m (k'' + 1) * (m + (k'' + 1) + 1) :=
            Nat.mul_lt_mul_of_pos_left h2 hpos

theorem dvd_lcmBlock_of_mem {n k i : Nat} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    n + i ∣ lcmBlock n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [lcmBlock]
    by_cases heq : i = k + 1
    · subst heq
      have : n + (k + 1) = n + k + 1 := by omega
      rw [this]
      exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem prime_pow_dvd_lcmBlock_iff {p n k s : Nat} (hp : IsPrime p) (hs : s ≥ 1) :
    p ^ s ∣ lcmBlock n k ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ p ^ s ∣ n + i := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp [lcmBlock] at h
      have hge : p ^ s ≥ 2 := by
        have h1 : p ^ 1 ≤ p ^ s := Nat.pow_le_pow_right (by have := hp.1; omega) hs
        simp at h1
        have := hp.1
        omega
      omega
    · rintro ⟨i, hi1, hi0, _⟩; omega
  | succ k ih =>
    simp only [lcmBlock]
    rw [prime_pow_dvd_lcm_iff hp (lcmBlock_pos n k) (Nat.succ_pos _)]
    constructor
    · intro h
      rcases h with hleft | hright
      · rcases ih.mp hleft with ⟨i, hi1, hik, hd⟩
        exact ⟨i, hi1, by omega, hd⟩
      · exact ⟨k + 1, by omega, Nat.le_refl _, by simpa [Nat.add_assoc] using hright⟩
    · rintro ⟨i, hi1, hik, hd⟩
      by_cases heq : i = k + 1
      · right
        subst heq
        simpa [Nat.add_assoc] using hd
      · left
        exact ih.mpr ⟨i, hi1, by omega, hd⟩

theorem vp_mem_le_vp_lcmBlock {p n k i : Nat} (hp : p ≥ 2) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    vp p (n + i) ≤ vp p (lcmBlock n k) := by
  have hdvd : n + i ∣ lcmBlock n k := dvd_lcmBlock_of_mem hi1 hik
  have hpow : p ^ vp p (n + i) ∣ lcmBlock n k :=
    Nat.dvd_trans (pow_vp_dvd hp (by omega)) hdvd
  exact (pow_dvd_iff_le_vp hp (lcmBlock_pos n k)).mp hpow

/-! ## Section 3: Valuation-Counting Identity and Exact Peak Uniqueness -/

theorem sumRange_congr {f g : Nat → Nat} {E : Nat} (h : ∀ s, 1 ≤ s → s ≤ E → f s = g s) :
    sumRange f E = sumRange g E := by
  induction E with
  | zero => rfl
  | succ E ih =>
    simp only [sumRange]
    rw [ih (fun s h1 h2 => h s h1 (by omega)), h (E + 1) (by omega) (Nat.le_refl _)]

theorem sumRange_zero (E : Nat) : sumRange (fun _ => 0) E = 0 := by
  induction E with
  | zero => rfl
  | succ E ih => simp [sumRange, ih]

theorem sumRange_add (f g : Nat → Nat) (E : Nat) :
    sumRange (fun s => f s + g s) E = sumRange f E + sumRange g E := by
  induction E with
  | zero => rfl
  | succ E ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_indicator_le (v E : Nat) (h : v ≤ E) :
    sumRange (fun s => if s ≤ v then 1 else 0) E = v := by
  induction E generalizing v with
  | zero =>
    have hv : v = 0 := by omega
    subst hv; rfl
  | succ E ih =>
    simp only [sumRange]
    by_cases hv : v = E + 1
    · subst hv
      have h1 : sumRange (fun s => if s ≤ E + 1 then 1 else 0) E =
                sumRange (fun s => if s ≤ E then 1 else 0) E := by
        apply sumRange_congr
        intro s _ h2
        have a : s ≤ E + 1 := by omega
        simp [a, h2]
      rw [h1, ih E (Nat.le_refl E)]
      simp
    · have hle : v ≤ E := by omega
      have hnot : ¬ (E + 1 ≤ v) := by omega
      rw [ih v hle]
      simp [hnot]

/-- Fundamental identity:
    v_p(∏_{i=1}^k (n + i)) = ∑_{s=1}^{E} countDiv (p^s) n k
    for every E ≥ v_p(L_k(n)). -/
theorem vp_prodBlock_eq_sum_countDiv {p n k E : Nat} (hp : IsPrime p)
    (hE : vp p (lcmBlock n k) ≤ E) :
    vp p (prodBlock n k) = sumRange (fun s => countDiv (p ^ s) n k) E := by
  induction k with
  | zero =>
    simp only [prodBlock, vp_one hp.1, countDiv]
    exact (sumRange_zero E).symm
  | succ k ih =>
    have hE_prev : vp p (lcmBlock n k) ≤ E := by
      have hdvd : lcmBlock n k ∣ lcmBlock n (k + 1) := Nat.dvd_lcm_left _ _
      have hle : vp p (lcmBlock n k) ≤ vp p (lcmBlock n (k + 1)) :=
        (pow_dvd_iff_le_vp hp.1 (lcmBlock_pos n (k + 1))).mp
          (Nat.dvd_trans (pow_vp_dvd hp.1 (lcmBlock_pos n k)) hdvd)
      omega
    have hE_last : vp p (n + k + 1) ≤ E := by
      have hle := vp_mem_le_vp_lcmBlock (n := n) (k := k + 1) (i := k + 1) hp.1 (by omega) (Nat.le_refl _)
      have heq : n + (k + 1) = n + k + 1 := by omega
      rw [heq] at hle
      omega
    simp only [prodBlock, countDiv]
    rw [vp_mul hp (prodBlock_pos n k) (Nat.succ_pos _), ih hE_prev, sumRange_add]
    congr 1
    have hind : sumRange (fun s => if p ^ s ∣ n + k + 1 then 1 else 0) E =
                sumRange (fun s => if s ≤ vp p (n + k + 1) then 1 else 0) E := by
      apply sumRange_congr
      intro s _ _
      have hiff := pow_dvd_iff_le_vp (x := n + k + 1) (s := s) hp.1 (Nat.succ_pos _)
      by_cases h : s ≤ vp p (n + k + 1)
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    rw [hind, sumRange_indicator_le _ _ hE_last]

/-- Exact v_p-Peak Uniqueness Lemma:
    If d ≥ k, at most one index i ∈ {1, ..., k} satisfies d ∣ (n + i). -/
theorem vp_peak_unique {d n k i j : Nat} (hd : d ≥ k)
    (hi1 : 1 ≤ i) (hik : i ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hdi : d ∣ n + i) (hdj : d ∣ n + j) : i = j := by
  exact Classical.byContradiction fun hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hadd : (j - i) + (n + i) = n + j := by omega
      have hdvd : d ∣ j - i := (dvd_add_left_iff hdi).mp (by rwa [hadd])
      have hpos : j - i > 0 := by omega
      have hle : d ≤ j - i := Nat.le_of_dvd hpos hdvd
      omega
    · have hadd : (i - j) + (n + j) = n + i := by omega
      have hdvd : d ∣ i - j := (dvd_add_left_iff hdj).mp (by rwa [hadd])
      have hpos : i - j > 0 := by omega
      have hle : d ≤ i - j := Nat.le_of_dvd hpos hdvd
      omega

/-! ## Section 4: The Three Elementary Counting Lemmas -/

/-- Lemma 1 (Shift Invariance): If d ∣ D, then countDiv d (n + D) k = countDiv d n k. -/
theorem countDiv_shift_of_dvd {d n D k : Nat} (hD : d ∣ D) :
    countDiv d (n + D) k = countDiv d n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [countDiv, ih]
    have hrew : n + D + k + 1 = (n + k + 1) + D := by omega
    rw [hrew]
    have hiff := dvd_add_left_iff (a := n + k + 1) hD
    by_cases h : d ∣ n + k + 1
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]

theorem countDiv_eq_zero_of_forall_not_dvd {d n k : Nat}
    (h : ∀ i, 1 ≤ i → i ≤ k → ¬ (d ∣ n + i)) : countDiv d n k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [countDiv]
    have h1 := ih (fun i hi1 hik => h i hi1 (by omega))
    have h2 : ¬ (d ∣ n + k + 1) := by
      have := h (k + 1) (by omega) (Nat.le_refl _)
      simpa [Nat.add_assoc] using this
    simp [h1, h2]

theorem countDiv_split (d n a b : Nat) :
    countDiv d n (a + b) = countDiv d n a + countDiv d (n + a) b := by
  induction b with
  | zero => simp [countDiv]
  | succ b ih =>
    have hrew : a + (b + 1) = (a + b) + 1 := by omega
    rw [hrew]
    simp only [countDiv, ih]
    have hrew2 : n + (a + b) + 1 = n + a + b + 1 := by omega
    rw [hrew2]
    omega

/-- Lemma 2 (Large Modulus Uniqueness):
    If d ≥ k and there exists i ∈ {1, ..., k} with d ∣ (n + i), then countDiv d n k = 1. -/
theorem countDiv_eq_one_of_ge {d n k : Nat} (hd : d ≥ k)
    (hex : ∃ i, 1 ≤ i ∧ i ≤ k ∧ d ∣ n + i) : countDiv d n k = 1 := by
  rcases hex with ⟨i0, hi1, hik, hdi0⟩
  have hk_split : k = (i0 - 1) + 1 + (k - i0) := by omega
  rw [hk_split, countDiv_split, countDiv_split]
  have hleft : countDiv d n (i0 - 1) = 0 := by
    apply countDiv_eq_zero_of_forall_not_dvd
    intro i h1 h2 hdi
    have heq := vp_peak_unique hd h1 (by omega) hi1 hik hdi hdi0
    omega
  have hmid : countDiv d (n + (i0 - 1)) 1 = 1 := by
    simp only [countDiv]
    have hrew : n + (i0 - 1) + 0 + 1 = n + i0 := by omega
    rw [hrew]
    simp [hdi0]
  have hright : countDiv d (n + ((i0 - 1) + 1)) (k - i0) = 0 := by
    apply countDiv_eq_zero_of_forall_not_dvd
    intro j hj1 hjk hdj
    have hrew : n + ((i0 - 1) + 1) + j = n + (i0 + j) := by omega
    rw [hrew] at hdj
    have heq := vp_peak_unique hd hi1 hik (by omega) (by omega) hdi0 hdj
    omega
  rw [hleft, hmid, hright]

/-- Every block of d consecutive positive integers contains exactly one multiple of d. -/
theorem countDiv_self {d n : Nat} (hd : d > 0) : countDiv d n d = 1 := by
  apply countDiv_eq_one_of_ge (Nat.le_refl d)
  let r := n % d
  have hr_lt : r < d := Nat.mod_lt n hd
  refine ⟨d - r, by omega, by omega, ?_⟩
  have hdiv : n + (d - r) = (n / d + 1) * d := by
    have hmod := Nat.div_add_mod n d
    have : d * (n / d) + r = n := hmod
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / d) d]
    omega
  rw [hdiv]
  exact Nat.dvd_mul_left d (n / d + 1)

/-- Lemma 3 (Divisor-Length Invariance):
    If d > 0 and d ∣ k, then countDiv d n k = k / d (independent of n!). -/
theorem countDiv_of_dvd_length {d n k : Nat} (hd : d > 0) (hdk : d ∣ k) :
    countDiv d n k = k / d := by
  rcases hdk with ⟨q, rfl⟩
  rw [Nat.mul_div_cancel_left q hd]
  induction q generalizing n with
  | zero => simp [countDiv]
  | succ q ih =>
    rw [Nat.mul_succ, countDiv_split, ih, countDiv_self hd]

/-! ## Section 5: Pointwise Ultrametric Lemmas (for Theorem A) -/

/-- If v_p(a) < v_p(D), then v_p(a + D) = v_p(a). -/
theorem vp_add_of_lt {p a D : Nat} (hp : p ≥ 2) (ha : a > 0) (hD : D > 0)
    (hlt : vp p a < vp p D) : vp p (a + D) = vp p a := by
  apply vp_eq_of_dvd_of_not_dvd hp (by omega)
  · have h1 : p ^ vp p a ∣ a := pow_vp_dvd hp ha
    have h2 : p ^ vp p a ∣ D := (pow_dvd_iff_le_vp hp hD).mpr (by omega)
    exact Nat.dvd_add h1 h2
  · intro hcontra
    have h2 : p ^ (vp p a + 1) ∣ D := (pow_dvd_iff_le_vp hp hD).mpr (by omega)
    have h1 : p ^ (vp p a + 1) ∣ a := (dvd_add_left_iff h2).mp hcontra
    exact not_pow_vp_succ_dvd hp ha h1

/-- If v_p(a) = e ≤ v_p(D) and v_p(a + D) ≤ e, then v_p(a + D) = e. -/
theorem vp_add_of_eq_max {p a D e : Nat} (hp : p ≥ 2) (ha : a > 0) (hD : D > 0)
    (hva : vp p a = e) (hvD : e ≤ vp p D) (hub : vp p (a + D) ≤ e) :
    vp p (a + D) = e := by
  have h1 : p ^ e ∣ a := (pow_dvd_iff_le_vp hp ha).mpr (by omega)
  have h2 : p ^ e ∣ D := (pow_dvd_iff_le_vp hp hD).mpr hvD
  have hge : e ≤ vp p (a + D) := (pow_dvd_iff_le_vp hp (by omega)).mp (Nat.dvd_add h1 h2)
  omega

/-- Pointwise Valuation Preservation (Theorem A local killer):
    If L_k(m) = L_k(n), m > n, and v_p(m - n) ≥ v_p(L_k(n)), then
    v_p(m + i) = v_p(n + i) for EVERY i ∈ {1, ..., k}. -/
theorem vp_shift_eq_forall_of_vp_lcm_le {p n m k i : Nat} (hp : p ≥ 2)
    (hnm : n < m) (hlcm : lcmBlock m k = lcmBlock n k)
    (hD : vp p (lcmBlock n k) ≤ vp p (m - n))
    (hi1 : 1 ≤ i) (hik : i ≤ k) :
    vp p (m + i) = vp p (n + i) := by
  have hm_eq : m + i = (n + i) + (m - n) := by omega
  rw [hm_eq]
  have hle_n : vp p (n + i) ≤ vp p (lcmBlock n k) := vp_mem_le_vp_lcmBlock hp hi1 hik
  have hle_m : vp p ((n + i) + (m - n)) ≤ vp p (lcmBlock n k) := by
    rw [← hm_eq, ← hlcm]
    exact vp_mem_le_vp_lcmBlock hp hi1 hik
  by_cases hlt : vp p (n + i) < vp p (lcmBlock n k)
  · exact vp_add_of_lt hp (by omega) (by omega) (by omega)
  · have heq : vp p (n + i) = vp p (lcmBlock n k) := by omega
    rw [heq]
    exact vp_add_of_eq_max hp (by omega) (by omega) heq hD hle_m

/-! ## Section 6: Master Local p-adic Conservation & CRT-Adversary Elimination Theorems -/

/-- Master Local p-adic Conservation Theorem:
    Suppose L_k(m) = L_k(n) with m > n, D = m - n, and p is prime.
    If for every s ≥ 1 with p^s < k we have (p^s ∣ k ∨ p^s ∣ D ∨ s > v_p(L_k(n))),
    then v_p(∏_{i=1}^k (m + i)) = v_p(∏_{i=1}^k (n + i)). -/
theorem vp_prodBlock_eq_of_local_cond {p n m k : Nat} (hp : IsPrime p)
    (hnm : n < m) (hlcm : lcmBlock m k = lcmBlock n k)
    (hcond : ∀ s, s ≥ 1 → p ^ s < k →
      p ^ s ∣ k ∨ p ^ s ∣ (m - n) ∨ vp p (lcmBlock n k) < s) :
    vp p (prodBlock m k) = vp p (prodBlock n k) := by
  let E := vp p (lcmBlock n k)
  have hEm : vp p (lcmBlock m k) = E := by rw [hlcm]
  rw [vp_prodBlock_eq_sum_countDiv hp (by rw [hEm]; exact Nat.le_refl E),
      vp_prodBlock_eq_sum_countDiv hp (Nat.le_refl E)]
  apply sumRange_congr
  intro s hs1 hsE
  have hp_pos : p ^ s > 0 := Nat.pow_pos (by have := hp.1; omega)
  by_cases hlt : p ^ s < k
  · rcases hcond s hs1 hlt with hdvd_k | hdvd_D | hgt_E
    · rw [countDiv_of_dvd_length hp_pos hdvd_k, countDiv_of_dvd_length hp_pos hdvd_k]
    · have hm_eq : m = n + (m - n) := by omega
      rw [hm_eq, countDiv_shift_of_dvd hdvd_D]
    · omega
  · have hge : p ^ s ≥ k := by omega
    have hps_n : p ^ s ∣ lcmBlock n k :=
      (pow_dvd_iff_le_vp hp.1 (lcmBlock_pos n k)).mpr hsE
    have hps_m : p ^ s ∣ lcmBlock m k := by rw [hlcm]; exact hps_n
    have hex_n := (prime_pow_dvd_lcmBlock_iff hp hs1).mp hps_n
    have hex_m := (prime_pow_dvd_lcmBlock_iff hp hs1).mp hps_m
    rw [countDiv_eq_one_of_ge hge hex_m, countDiv_eq_one_of_ge hge hex_n]

/-- Master Global Elimination Theorem:
    For all k ≥ 1 and m > n ≥ 0, if every prime power p^s < k not dividing k
    satisfies p^s ∣ (m - n) or s > v_p(L_k(n)), then L_k(m) ≠ L_k(n). -/
theorem lcmBlock_ne_of_local_cond {n m k : Nat} (hk : k ≥ 1) (hnm : n < m)
    (hcond : ∀ p s, IsPrime p → s ≥ 1 → p ^ s < k →
      p ^ s ∣ k ∨ p ^ s ∣ (m - n) ∨ vp p (lcmBlock n k) < s) :
    lcmBlock m k ≠ lcmBlock n k := by
  intro hlcm
  have hvp_eq : ∀ p, IsPrime p → vp p (prodBlock m k) = vp p (prodBlock n k) :=
    fun p hp => vp_prodBlock_eq_of_local_cond hp hnm hlcm (fun s hs1 hlt => hcond p s hp hs1 hlt)
  have hprod_eq : prodBlock m k = prodBlock n k :=
    eq_of_vp_eq (prodBlock_pos m k) (prodBlock_pos n k) hvp_eq
  have hprod_lt : prodBlock n k < prodBlock m k := prodBlock_strict_mono hk hnm
  omega

/-! ## Section 7: The Exact Sharp Modulus M*_k, Theorem B+, Theorem B, and Theorem A -/

def hasDivisorIn (n : Nat) : Nat → Nat → Bool
  | _, 0 => false
  | d, fuel + 1 => if n % d == 0 then true else hasDivisorIn n (d + 1) fuel

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else !hasDivisorIn n 2 (n - 2)

def stripP (p : Nat) : Nat → Nat → Nat
  | 0, x => x
  | f + 1, x => if x % p == 0 then stripP p f (x / p) else x

def isPrimePowerAux (q : Nat) : Nat → Nat → Bool
  | _, 0 => false
  | p, fuel + 1 =>
    if isPrimeBool p && (q % p == 0) then
      stripP p q q == 1
    else
      isPrimePowerAux q (p + 1) fuel

def isPrimePowerBool (q : Nat) : Bool :=
  if q < 2 then false else isPrimePowerAux q 2 q

def sharpModulusAux (k : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 =>
    let prev := sharpModulusAux k j
    if isPrimePowerBool (j + 1) && (k % (j + 1) != 0) then
      Nat.lcm prev (j + 1)
    else
      prev

/-- Exact sharp CRT-adversary modulus:
    M*_k := lcm { q ∈ {1, ..., k-1} : q is a prime power and ¬(q ∣ k) }. -/
def sharpModulus (k : Nat) : Nat := sharpModulusAux k (k - 1)

theorem hasDivisorIn_true_iff {n d fuel : Nat} (hd : d ≥ 1) :
    hasDivisorIn n d fuel = true ↔ ∃ x, d ≤ x ∧ x < d + fuel ∧ x ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp [hasDivisorIn]
    omega
  | succ f ih =>
    simp only [hasDivisorIn]
    by_cases hmod : n % d = 0
    · have hbeq : (n % d == 0) = true := by simp [hmod]
      rw [hbeq]
      simp only [↓reduceIte, true_iff]
      exact ⟨d, Nat.le_refl d, by omega, Nat.dvd_of_mod_eq_zero hmod⟩
    · have hbeq : (n % d == 0) = false := by simp [hmod]
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (by omega)]
      constructor
      · rintro ⟨x, hx1, hx2, hxd⟩
        exact ⟨x, by omega, by omega, hxd⟩
      · rintro ⟨x, hx1, hx2, hxd⟩
        have hne : x ≠ d := by
          intro heq; subst heq; exact hmod (Nat.mod_eq_zero_of_dvd hxd)
        exact ⟨x, by omega, by omega, hxd⟩

theorem isPrimeBool_eq_true_of_isPrime {p : Nat} (hp : IsPrime p) :
    isPrimeBool p = true := by
  unfold isPrimeBool
  have hge : ¬ (p < 2) := by have := hp.1; omega
  simp only [hge, ↓reduceIte, Bool.not_eq_true']
  cases h : hasDivisorIn p 2 (p - 2) with
  | false => rfl
  | true =>
    exfalso
    rcases (hasDivisorIn_true_iff (by decide)).mp h with ⟨x, hx1, hx2, hxd⟩
    rcases hp.2 x hxd with h1 | h2 <;> omega

theorem isPrime_of_isPrimeBool_eq_true {p : Nat} (h : isPrimeBool p = true) : IsPrime p := by
  unfold isPrimeBool at h
  by_cases hlt : p < 2
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte, Bool.not_eq_true'] at h
    refine ⟨by omega, fun d hd => ?_⟩
    by_cases hd1 : d = 1
    · left; exact hd1
    · by_cases hdp : d = p
      · right; exact hdp
      · exfalso
        have hd_pos : d > 0 := Nat.pos_of_dvd_of_pos hd (by omega)
        have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hd
        have htrue : hasDivisorIn p 2 (p - 2) = true :=
          (hasDivisorIn_true_iff (by decide)).mpr ⟨d, by omega, by omega, hd⟩
        rw [h] at htrue
        cases htrue

theorem stripP_pow {p : Nat} (hp : p ≥ 2) :
    ∀ s fuel, p ^ s ≤ fuel → stripP p fuel (p ^ s) = 1 := by
  intro s
  induction s with
  | zero =>
    intro fuel hf
    cases fuel with
    | zero => simp at hf
    | succ f =>
      simp only [Nat.pow_zero, stripP]
      have hmod : 1 % p ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have hbeq : (1 % p == 0) = false := by simp [hmod]
      rw [hbeq]
      rfl
  | succ s ih =>
    intro fuel hf
    cases fuel with
    | zero =>
      have : p ^ (s + 1) > 0 := Nat.pow_pos (by omega)
      omega
    | succ f =>
      simp only [stripP]
      have hpow : p ^ (s + 1) = p ^ s * p := Nat.pow_succ p s
      have hdvd : p ∣ p ^ (s + 1) := by rw [hpow]; exact Nat.dvd_mul_left p _
      have hmod : p ^ (s + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hbeq : (p ^ (s + 1) % p == 0) = true := by simp [hmod]
      rw [hbeq]
      simp only [↓reduceIte]
      have hdiv : p ^ (s + 1) / p = p ^ s := by
        rw [hpow]
        exact Nat.mul_div_cancel (p ^ s) (by omega)
      rw [hdiv]
      have hlt : p ^ s < p ^ (s + 1) := by
        rw [hpow]
        have hpos : p ^ s > 0 := Nat.pow_pos (by omega)
        calc p ^ s = p ^ s * 1 := (Nat.mul_one _).symm
          _ < p ^ s * p := Nat.mul_lt_mul_of_pos_left (by omega) hpos
      exact ih f (by omega)

theorem isPrimePowerBool_prime_pow {p s : Nat} (hp : IsPrime p) (hs : s ≥ 1) :
    isPrimePowerBool (p ^ s) = true := by
  unfold isPrimePowerBool
  have hge2 : p ^ s ≥ 2 := by
    have h1 : p ^ 1 ≤ p ^ s := Nat.pow_le_pow_right (by have := hp.1; omega) hs
    simp at h1
    have := hp.1
    omega
  have hnotlt : ¬ (p ^ s < 2) := by omega
  simp only [hnotlt, ↓reduceIte]
  suffices ∀ fuel d, 2 ≤ d → d ≤ p → p < d + fuel →
      isPrimePowerAux (p ^ s) d fuel = true by
    have hp_le : p ≤ p ^ s := by
      have h1 : p ^ 1 ≤ p ^ s := Nat.pow_le_pow_right (by have := hp.1; omega) hs
      simpa using h1
    exact this (p ^ s) 2 (Nat.le_refl 2) hp.1 (by omega)
  intro fuel
  induction fuel with
  | zero => intro d _ h1 h2; omega
  | succ f ih =>
    intro d hd2 hdp hlt
    simp only [isPrimePowerAux]
    by_cases hcond : (isPrimeBool d && (p ^ s % d == 0)) = true
    · rw [hcond]
      simp only [↓reduceIte]
      have hboth := Bool.and_eq_true _ _ |>.mp hcond
      have hprime_d : IsPrime d := isPrime_of_isPrimeBool_eq_true hboth.1
      have hdvd_d : d ∣ p ^ s := Nat.dvd_of_mod_eq_zero (by simpa using hboth.2)
      have hd_dvd_p : d ∣ p := prime_dvd_pow hprime_d hdvd_d
      rcases hp.2 d hd_dvd_p with h1 | hdp_eq
      · omega
      · rw [hdp_eq, stripP_pow hp.1 s (p ^ s) (Nat.le_refl _)]
        rfl
    · have hfalse : (isPrimeBool d && (p ^ s % d == 0)) = false := by
        cases h : (isPrimeBool d && (p ^ s % d == 0))
        · rfl
        · exact absurd h hcond
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : d ≠ p := by
        intro heq
        have h1 : isPrimeBool p = true := isPrimeBool_eq_true_of_isPrime hp
        have h2 : p ∣ p ^ s := by
          cases s with
          | zero => omega
          | succ s' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _
        have h3 : (p ^ s % p == 0) = true := by simp [Nat.mod_eq_zero_of_dvd h2]
        rw [heq, h1, h3] at hfalse
        cases hfalse
      exact ih (d + 1) (by omega) (by omega) (by omega)

theorem dvd_sharpModulusAux_of_prime_pow {k j p s : Nat} (hp : IsPrime p) (hs : s ≥ 1)
    (hle : p ^ s ≤ j) (hndvd : ¬ (p ^ s ∣ k)) :
    p ^ s ∣ sharpModulusAux k j := by
  induction j with
  | zero =>
    have : p ^ s > 0 := Nat.pow_pos (by have := hp.1; omega)
    omega
  | succ j ih =>
    simp only [sharpModulusAux]
    by_cases heq : p ^ s = j + 1
    · rw [← heq]
      have hpp : isPrimePowerBool (p ^ s) = true := isPrimePowerBool_prime_pow hp hs
      have hmod : k % (p ^ s) ≠ 0 := fun hm => hndvd (Nat.dvd_of_mod_eq_zero hm)
      have hne : (k % (p ^ s) != 0) = true := by simp [hmod]
      simp only [hpp, hne, Bool.and_self, ↓reduceIte]
      exact Nat.dvd_lcm_right _ _
    · have hprev := ih (by omega)
      split
      · exact Nat.dvd_trans hprev (Nat.dvd_lcm_left _ _)
      · exact hprev

/-- Ultimate Sharp Theorem B* (Exact Modulus M*_k):
    For ALL k ≥ 1 and ALL m > n ≥ 0, if M*_k ∣ (m - n), then L_k(m) ≠ L_k(n). -/
theorem lcmBlock_ne_of_sharpModulus_dvd_diff {n m k : Nat} (hk : k ≥ 1) (hnm : n < m)
    (hD : sharpModulus k ∣ (m - n)) :
    lcmBlock m k ≠ lcmBlock n k := by
  apply lcmBlock_ne_of_local_cond hk hnm
  intro p s hp hs1 hlt
  by_cases hdk : p ^ s ∣ k
  · left; exact hdk
  · right; left
    have h1 : p ^ s ∣ sharpModulus k :=
      dvd_sharpModulusAux_of_prime_pow hp hs1 (by omega) hdk
    exact Nat.dvd_trans h1 hD

/-- Sharpened Theorem B+:
    For ALL k ≥ 1 and ALL m > n ≥ 0, if L_{k-1}(0) ∣ (m - n), then L_k(m) ≠ L_k(n). -/
theorem lcmBlock_ne_of_lcmBlock_pred_dvd_diff {n m k : Nat} (hk : k ≥ 1) (hnm : n < m)
    (hD : lcmBlock 0 (k - 1) ∣ (m - n)) :
    lcmBlock m k ≠ lcmBlock n k := by
  apply lcmBlock_ne_of_local_cond hk hnm
  intro p s hp hs1 hlt
  right; left
  have hpos : p ^ s ≥ 1 := Nat.pow_pos (by have := hp.1; omega)
  have hmem : p ^ s ∣ lcmBlock 0 (k - 1) := by
    simpa using dvd_lcmBlock_of_mem (n := 0) (k := k - 1) (i := p ^ s) hpos (by omega)
  exact Nat.dvd_trans hmem hD

/-- Theorem B (Complete CRT-Adversary Kill):
    For ALL k ≥ 1 and ALL m > n ≥ 0, if L_k(0) ∣ (m - n), then L_k(m) ≠ L_k(n). -/
theorem lcmBlock_ne_of_lcmBlock_zero_dvd_diff {n m k : Nat} (hk : k ≥ 1) (hnm : n < m)
    (hD : lcmBlock 0 k ∣ (m - n)) :
    lcmBlock m k ≠ lcmBlock n k := by
  have hpred : lcmBlock 0 (k - 1) ∣ lcmBlock 0 k := by
    cases k with
    | zero => omega
    | succ k' => exact Nat.dvd_lcm_left _ _
  exact lcmBlock_ne_of_lcmBlock_pred_dvd_diff hk hnm (Nat.dvd_trans hpred hD)

/-- Theorem A (Exact L_k(n)_{≤ k} ∣ (m - n) Kill):
    For ALL k ≥ 1 and ALL m > n ≥ 0, if v_p(m - n) ≥ v_p(L_k(n)) for all primes p ≤ k
    (equivalently, L_k(n)_{≤ k} ∣ (m - n)), then L_k(m) ≠ L_k(n). -/
theorem lcm_eq_false_of_smooth_lcm_dvd_diff {n m k : Nat} (hk : k ≥ 1) (hnm : n < m)
    (hD : ∀ p, IsPrime p → p ≤ k → p ^ vp p (lcmBlock n k) ∣ (m - n)) :
    lcmBlock m k ≠ lcmBlock n k := by
  apply lcmBlock_ne_of_local_cond hk hnm
  intro p s hp hs1 hlt
  by_cases hsE : s ≤ vp p (lcmBlock n k)
  · right; left
    have hp_le : p ≤ k := by
      have h1 : p ^ 1 ≤ p ^ s := Nat.pow_le_pow_right (by have := hp.1; omega) hs1
      simp at h1
      omega
    exact Nat.dvd_trans (Nat.pow_dvd_pow p hsE) (hD p hp hp_le)
  · right; right; omega

/-! ## Section 8: Concrete Unconditional Corollaries -/

theorem erdos_677_k1 {n m : Nat} (hnm : n < m) :
    lcmBlock m 1 ≠ lcmBlock n 1 := by
  have hM : sharpModulus 1 = 1 := by decide
  exact lcmBlock_ne_of_sharpModulus_dvd_diff (by decide) hnm (by rw [hM]; exact Nat.one_dvd _)

theorem erdos_677_k2 {n m : Nat} (hnm : n < m) :
    lcmBlock m 2 ≠ lcmBlock n 2 := by
  have hM : sharpModulus 2 = 1 := by decide
  exact lcmBlock_ne_of_sharpModulus_dvd_diff (by decide) hnm (by rw [hM]; exact Nat.one_dvd _)

theorem erdos_677_k3_even_diff {n m : Nat} (hnm : n < m) (h2 : 2 ∣ (m - n)) :
    lcmBlock m 3 ≠ lcmBlock n 3 := by
  have hM : sharpModulus 3 = 2 := by decide
  exact lcmBlock_ne_of_sharpModulus_dvd_diff (by decide) hnm (by rw [hM]; exact h2)

theorem erdos_677_k4_three_dvd_diff {n m : Nat} (hnm : n < m) (h3 : 3 ∣ (m - n)) :
    lcmBlock m 4 ≠ lcmBlock n 4 := by
  have hM : sharpModulus 4 = 3 := by decide
  exact lcmBlock_ne_of_sharpModulus_dvd_diff (by decide) hnm (by rw [hM]; exact h3)

theorem erdos_677_k6_twenty_dvd_diff {n m : Nat} (hnm : n < m) (h20 : 20 ∣ (m - n)) :
    lcmBlock m 6 ≠ lcmBlock n 6 := by
  have hM : sharpModulus 6 = 20 := by decide
  exact lcmBlock_ne_of_sharpModulus_dvd_diff (by decide) hnm (by rw [hM]; exact h20)

end Erdos677CRTAdversary

