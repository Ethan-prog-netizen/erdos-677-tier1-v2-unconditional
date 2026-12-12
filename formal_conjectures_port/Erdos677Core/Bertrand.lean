import Erdos677Core.Basic

namespace Erdos677Core

/-!
# Self-Contained Pure `Init` Proof of Bertrand's Postulate (Erdős 1932)

Proves `bertrand_postulate : ∀ n, 1 ≤ n → ∃ p, IsPrime p ∧ n < p ∧ p ≤ 2 * n`
using Erdős's 1932 central binomial proof with the 11-prime Landau ladder for `n < 631`.
Also provides elementary polynomial-vs-exponential helpers reused in `SylvesterSchur.lean`.
-/

/-- Elementary exponential-vs-polynomial lemma: `q^3 < 2^q` for all `q ≥ 10`. -/
theorem pow_three_lt_two_pow {q : Nat} (hq : 10 ≤ q) : q ^ 3 < 2 ^ q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases h10 : q < 10
    · have : q = 9 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have hcube : (q + 1) ^ 3 ≤ 2 * q ^ 3 := by
        -- (q+1)^3 = q^3 + 3q^2 + 3q + 1 ≤ 2q^3 for q ≥ 10 since 3q^2 + 3q + 1 ≤ 4q^2 ≤ q^3
        have h1 : (q + 1) ^ 3 = q * q * q + 3 * (q * q) + 3 * q + 1 := by
          have hsq : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
            rw [Nat.add_mul, Nat.mul_add]; omega
          calc (q + 1) ^ 3 = (q + 1) * (q + 1) * (q + 1) := by simp [Nat.pow_succ]
            _ = (q * q + 2 * q + 1) * (q + 1) := by rw [hsq]
            _ = (q * q + 2 * q + 1) * q + (q * q + 2 * q + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = q * q * q + 2 * (q * q) + q + (q * q + 2 * q + 1) := by
                rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 q q]
            _ = q * q * q + 3 * (q * q) + 3 * q + 1 := by omega
        have h2 : q ^ 3 = q * q * q := by simp [Nat.pow_succ]
        have h3 : 3 * (q * q) + 3 * q + 1 ≤ 4 * (q * q) := by
          have : 3 * q + 1 ≤ q * q := by
            have : 10 * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
            omega
          omega
        have h4 : 4 * (q * q) ≤ q * q * q := by
          have : 4 * (q * q) ≤ q * (q * q) := Nat.mul_le_mul_right (q * q) (by omega)
          rwa [Nat.mul_assoc]
        omega
      have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-- Elementary exponential-vs-polynomial lemma: `q^4 < 2^q` for all `q ≥ 17`. -/
theorem pow_four_lt_two_pow {q : Nat} (hq : 17 ≤ q) : q ^ 4 < 2 ^ q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases h17 : q < 17
    · have : q = 16 := by omega
      subst this; decide
    · have hih := ih (by omega)
      -- (q+1)^4 ≤ 2 * q^4 for q ≥ 17 since (q+1)^4 = q^4 + 4q^3 + 6q^2 + 4q + 1 ≤ q^4 + 5q^3 ≤ 2q^4
      have hq17 : 17 ≤ q := by omega
      have hq2 : 17 * q ≤ q * q := Nat.mul_le_mul_right q hq17
      have hq3 : 17 * (q * q) ≤ q * (q * q) := Nat.mul_le_mul_right (q * q) hq17
      have hq4 : 17 * (q * (q * q)) ≤ q * (q * (q * q)) := Nat.mul_le_mul_right (q * (q * q)) hq17
      have hexp : (q + 1) ^ 4 =
          q * (q * (q * q)) + 4 * (q * (q * q)) + 6 * (q * q) + 4 * q + 1 := by
        have hsq : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
          rw [Nat.add_mul, Nat.mul_add]; omega
        have h4eq : (q + 1) ^ 4 = ((q + 1) * (q + 1)) * ((q + 1) * (q + 1)) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
        rw [h4eq, hsq]
        have a1 : (q * q) * (q * q) = q * (q * (q * q)) := by rw [Nat.mul_assoc]
        have a2 : (q * q) * (2 * q) = 2 * (q * (q * q)) := by
          rw [Nat.mul_left_comm (q * q), Nat.mul_assoc q]
        have a3 : (2 * q) * (q * q) = 2 * (q * (q * q)) := by rw [Nat.mul_assoc]
        have a4 : (2 * q) * (2 * q) = 4 * (q * q) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm q 2, ← Nat.mul_assoc]
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
            Nat.one_mul, Nat.mul_one, Nat.mul_one, a1, a2, a3, a4]
        omega
      have hq4_eq : q ^ 4 = q * (q * (q * q)) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
      have hstep : (q + 1) ^ 4 ≤ 2 * q ^ 4 := by omega
      have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-- Elementary exponential-vs-quadratic lemma: `40 * q * q < 2^q` for all `q ≥ 13`. -/
theorem mul_sq_lt_two_pow {q : Nat} (hq : 13 ≤ q) : 40 * q * q < 2 ^ q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases h13 : q < 13
    · have : q = 12 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have hq13 : 13 ≤ q := by omega
      have hq2 : 13 * q ≤ q * q := Nat.mul_le_mul_right q hq13
      have hsq : (q + 1) * (q + 1) ≤ 2 * (q * q) := by
        rw [Nat.add_mul, Nat.mul_add]; omega
      have hstep : 40 * (q + 1) * (q + 1) ≤ 2 * (40 * q * q) := by
        calc 40 * (q + 1) * (q + 1) = 40 * ((q + 1) * (q + 1)) := Nat.mul_assoc _ _ _
          _ ≤ 40 * (2 * (q * q)) := Nat.mul_le_mul_left 40 hsq
          _ = 2 * (40 * q * q) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
      have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-- 11-prime Landau ladder covering all `1 ≤ n < 631`. -/
private theorem bertrand_small {n : Nat} (hn1 : 1 ≤ n) (hn : n < 631) :
    ∃ p, IsPrime p ∧ n < p ∧ p ≤ 2 * n := by
  have p2 : IsPrime 2 := (isPrimeBool_iff 2).mp (by decide)
  have p3 : IsPrime 3 := (isPrimeBool_iff 3).mp (by decide)
  have p5 : IsPrime 5 := (isPrimeBool_iff 5).mp (by decide)
  have p7 : IsPrime 7 := (isPrimeBool_iff 7).mp (by decide)
  have p13 : IsPrime 13 := (isPrimeBool_iff 13).mp (by decide)
  have p23 : IsPrime 23 := (isPrimeBool_iff 23).mp (by decide)
  have p43 : IsPrime 43 := (isPrimeBool_iff 43).mp (by decide)
  have p83 : IsPrime 83 := (isPrimeBool_iff 83).mp (by decide)
  have p163 : IsPrime 163 := (isPrimeBool_iff 163).mp (by decide)
  have p317 : IsPrime 317 := (isPrimeBool_iff 317).mp (by decide)
  have p631 : IsPrime 631 := (isPrimeBool_iff 631).mp (by decide)
  by_cases h1 : n < 2
  · exact ⟨2, p2, by omega, by omega⟩
  by_cases h2 : n < 3
  · exact ⟨3, p3, by omega, by omega⟩
  by_cases h3 : n < 5
  · exact ⟨5, p5, by omega, by omega⟩
  by_cases h4 : n < 7
  · exact ⟨7, p7, by omega, by omega⟩
  by_cases h5 : n < 13
  · exact ⟨13, p13, by omega, by omega⟩
  by_cases h6 : n < 23
  · exact ⟨23, p23, by omega, by omega⟩
  by_cases h7 : n < 43
  · exact ⟨43, p43, by omega, by omega⟩
  by_cases h8 : n < 83
  · exact ⟨83, p83, by omega, by omega⟩
  by_cases h9 : n < 163
  · exact ⟨163, p163, by omega, by omega⟩
  by_cases h10 : n < 317
  · exact ⟨317, p317, by omega, by omega⟩
  exact ⟨631, p631, by omega, by omega⟩

/-- **Bertrand's Postulate** (unconditional, pure `Init` Lean 4.14.0):
    for every `n ≥ 1`, there exists a prime `p` with `n < p ≤ 2 * n`. -/
theorem bertrand_postulate {n : Nat} (hn : 1 ≤ n) :
    ∃ p, IsPrime p ∧ n < p ∧ p ≤ 2 * n := by
  by_cases hsmall : n < 631
  · exact bertrand_small hn hsmall
  · have hge : 631 ≤ n := Nat.le_of_not_lt hsmall
    -- Proof by contradiction using choose (2*n) n
    apply Classical.byContradiction
    intro hno
    -- Every prime dividing choose (2*n) n is ≤ 2*n, and by hno is ≤ n
    have hcap : ∀ p, IsPrime p → p ∣ choose (2 * n) n → p ≤ n := by
      intro p hp hdvd
      have hle2n : p ≤ 2 * n := by
        have hfact : p ∣ fact (2 * n) := by
          rw [← choose_mul_fact_mul_fact (n := 2 * n) (k := n) (by omega)]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd)
        -- If p > 2*n, p cannot divide (2*n)!
        apply Nat.le_of_not_lt
        intro hgt
        have hnd : ∀ a, a < p → ¬ (p ∣ fact a) := by
          intro a ha
          induction a with
          | zero =>
            intro h; simp only [fact] at h
            have := Nat.le_of_dvd (by decide) h; have := hp.1; omega
          | succ a iha =>
            simp only [fact]
            intro h
            rcases hp.dvd_mul h with h1 | h2
            · have := Nat.le_of_dvd (Nat.succ_pos a) h1; omega
            · exact iha (by omega) h2
        exact hnd (2 * n) hgt hfact
      apply Nat.le_of_not_lt
      intro hgt
      exact hno ⟨p, hp, hgt, hle2n⟩
    -- Every prime p with (2*n)/3 < p ≤ n and 2*n < p*p has vp p (choose (2*n) n) = 0
    have hvanish : ∀ p, IsPrime p → (2 * n) / 3 < p → p ≤ n → 2 * n < p * p →
        vp p (choose (2 * n) n) = 0 := by
      intro p hp hgt hle hsq
      have hsub : 2 * n - n = n := by omega
      exact vp_choose_eq_zero_of_third hp (by omega) hsq (by omega) hle (by omega)
    have hbound := choose_le_sqrt_mul_primorial (N := 2 * n) (K := n) (P := n) (Q := (2 * n) / 3)
      (by omega) (by omega) hcap hvanish
    have hmin : min n ((2 * n) / 3) = (2 * n) / 3 := by omega
    rw [hmin] at hbound
    have h4 := four_pow_le_choose_two_mul n
    have hprim := primorial_le_four_pow ((2 * n) / 3)
    have hpi := pi_le_div_three_add_two (isqrt (2 * n))
    let s := isqrt (2 * n)
    let e := s / 3 + 3
    have hcomb : 4 ^ n ≤ (2 * n + 1) ^ e * 4 ^ ((2 * n) / 3) := by
      calc 4 ^ n
          ≤ (2 * n + 1) * choose (2 * n) n := h4
        _ ≤ (2 * n + 1) * ((2 * n) ^ pi s * primorial ((2 * n) / 3)) := Nat.mul_le_mul_left _ hbound
        _ ≤ (2 * n + 1) * ((2 * n) ^ (s / 3 + 2) * 4 ^ ((2 * n) / 3)) := by
            apply Nat.mul_le_mul_left
            exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hpi) hprim
        _ = ((2 * n + 1) * (2 * n) ^ (s / 3 + 2)) * 4 ^ ((2 * n) / 3) := by rw [Nat.mul_assoc]
        _ ≤ ((2 * n + 1) * (2 * n + 1) ^ (s / 3 + 2)) * 4 ^ ((2 * n) / 3) := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = (2 * n + 1) ^ e * 4 ^ ((2 * n) / 3) := by
            have he : (2 * n + 1) * (2 * n + 1) ^ (s / 3 + 2) = (2 * n + 1) ^ e := by
              rw [show e = (s / 3 + 2) + 1 from rfl, Nat.pow_succ (2 * n + 1) (s / 3 + 2), Nat.mul_comm]
            rw [he]
    -- Cancel 4 ^ ((2*n)/3)
    let r := n - (2 * n) / 3
    have hr_add : r + (2 * n) / 3 = n := by omega
    have h4_split : 4 ^ n = 4 ^ r * 4 ^ ((2 * n) / 3) := by rw [← Nat.pow_add, hr_add]
    rw [h4_split] at hcomb
    have hkey : 4 ^ r ≤ (2 * n + 1) ^ e :=
      le_of_mul_le_mul_right hcomb (Nat.pow_pos (by decide))
    -- Now show (2*n + 1)^e < 4^r = 2^(2*r) via q = (2*r) / e
    have hs35 : 35 ≤ s := by
      apply Nat.le_of_not_lt
      intro hlt
      have h1 : s + 1 ≤ 35 := hlt
      have h2 : (s + 1) * (s + 1) ≤ 35 * 35 := Nat.mul_le_mul h1 h1
      have h3 : 2 * n < (s + 1) * (s + 1) := lt_succ_isqrt_sq (2 * n)
      omega
    have hs_sq : s * s ≤ 2 * n := isqrt_sq_le (2 * n)
    have h2r_ge : 2 * n ≤ 6 * r := by omega
    let q := (2 * r) / e
    have he_pos : 0 < e := by omega
    -- Show q ≥ 10: 10 * e ≤ 2 * r
    have hq10 : 10 ≤ q := by
      have h10e : 10 * e ≤ 2 * r := by
        -- 60 * e ≤ 20 * s + 180 ≤ 35 * s ≤ s * s ≤ 2 * n ≤ 6 * r => 10 * e ≤ r ≤ 2 * r!
        have h1 : 60 * e ≤ 20 * s + 180 := by omega
        have h2 : 35 * s ≤ s * s := Nat.mul_le_mul_right s hs35
        omega
      exact Nat.le_div_iff_mul_le he_pos |>.mpr h10e
    -- Show 2*n + 1 ≤ q^3
    have h2n_le_q3 : 2 * n + 1 ≤ q ^ 3 := by
      have hdiv_lt : 2 * r < (q + 1) * e := by
        have h1 : e * q + (2 * r) % e = 2 * r := Nat.div_add_mod (2 * r) e
        have h2 : (2 * r) % e < e := Nat.mod_lt (2 * r) he_pos
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q e]
        omega
      have h3e : 3 * e ≤ s + 9 := by omega
      have h2n_ub : 2 * n ≤ (q + 1) * (s + 9) := by
        calc 2 * n ≤ 6 * r := h2r_ge
          _ = 3 * (2 * r) := by omega
          _ ≤ 3 * ((q + 1) * e) := Nat.mul_le_mul_left 3 (Nat.le_of_lt hdiv_lt)
          _ = (q + 1) * (3 * e) := by rw [Nat.mul_left_comm]
          _ ≤ (q + 1) * (s + 9) := Nat.mul_le_mul_left _ h3e
      -- Since s ≥ 35, s + 9 ≤ 2 * s, so s * s ≤ 2 * n ≤ (q + 1) * (2 * s) => s ≤ 2 * (q + 1)
      have hs_ub : s ≤ 2 * (q + 1) := by
        have h1 : s * s ≤ (2 * (q + 1)) * s := by
          calc s * s ≤ 2 * n := hs_sq
            _ ≤ (q + 1) * (s + 9) := h2n_ub
            _ ≤ (q + 1) * (2 * s) := Nat.mul_le_mul_left _ (by omega)
            _ = (2 * (q + 1)) * s := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
        exact le_of_mul_le_mul_right h1 (by omega)
      -- Now 2*n + 1 ≤ (q + 1) * (2*(q + 1) + 9) + 1 ≤ 4 * (q + 1)^2 ≤ q^3 (for q ≥ 10)
      have hstep1 : 2 * n + 1 ≤ (q + 1) * (2 * q + 11) + 1 := by
        have : (q + 1) * (s + 9) ≤ (q + 1) * (2 * q + 11) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hstep2 : (q + 1) * (2 * q + 11) + 1 ≤ 4 * ((q + 1) * (q + 1)) := by
        have hsub : (q + 1) * (2 * q + 11) + 1 ≤ (q + 1) * (2 * q + 12) := by
          have : (q + 1) * (2 * q + 12) = (q + 1) * (2 * q + 11) + (q + 1) := by
            rw [show 2 * q + 12 = (2 * q + 11) + 1 from rfl, Nat.mul_add, Nat.mul_one]
          omega
        have hle : (q + 1) * (2 * q + 12) ≤ (q + 1) * (4 * (q + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have hexp : (q + 1) * (4 * (q + 1)) = 4 * ((q + 1) * (q + 1)) := by rw [Nat.mul_left_comm]
        omega
      have hstep3 : 4 * ((q + 1) * (q + 1)) ≤ q ^ 3 := by
        have hq3 : q ^ 3 = q * (q * q) := by simp [Nat.pow_succ, Nat.mul_assoc]
        have h1 : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
        have h2 : 10 * q ≤ q * q := Nat.mul_le_mul_right q hq10
        have h3 : 10 * (q * q) ≤ q * (q * q) := Nat.mul_le_mul_right (q * q) hq10
        omega
      omega
    have hlt : 2 * n + 1 < 2 ^ q := Nat.lt_of_le_of_lt h2n_le_q3 (pow_three_lt_two_pow hq10)
    have hpow_lt : (2 * n + 1) ^ e < (2 ^ q) ^ e := by
      -- Strict monotonicity of pow for e ≥ 1
      have hmono : ∀ (a b k : Nat), 1 ≤ k → a < b → a ^ k < b ^ k := by
        intro a b k hk hab
        induction k with
        | zero => omega
        | succ k ihk =>
          cases k with
          | zero => simpa using hab
          | succ k =>
            rw [Nat.pow_succ, Nat.pow_succ]
            have h1 := ihk (Nat.succ_pos k)
            calc a ^ (k + 1) * a ≤ a ^ (k + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt hab)
              _ < b ^ (k + 1) * b := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      exact hmono _ _ e he_pos hlt
    have hpow_le : (2 ^ q) ^ e ≤ 4 ^ r := by
      rw [← Nat.pow_mul, ← two_pow_two_mul r]
      exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self (2 * r) e)
    omega

end Erdos677Core
