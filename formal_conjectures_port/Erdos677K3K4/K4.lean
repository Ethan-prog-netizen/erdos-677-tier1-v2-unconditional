import Erdos677K3K4.K4Pell

/-!
# Erdős Problem #677 — Unconditional Proof for `k = 4` (Part 2: Jacobi Certificates & Main Theorem)

Proves `erdos_677_k4_strong` (`m ≥ n + 2 → L4 m ≠ L4 n`) and `erdos_677_k4` (`m ≥ n + 4 → L4 m ≠ L4 n`)
unconditionally in pure Lean 4.14.0 (`Init`-only, zero `sorry`, zero custom axioms, zero `native_decide`).
-/

namespace Erdos677K3K4

def noSqMod (p r : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => ((k * k) % p != r) && noSqMod p r k

theorem noSqMod_sound (p r : Nat) : ∀ n, noSqMod p r n = true → ∀ x, x < n → (x * x) % p ≠ r
  | 0, _, _, hx => by omega
  | n + 1, h, x, hx => by
    unfold noSqMod at h
    rw [Bool.and_eq_true] at h
    by_cases hxn : x = n
    · subst hxn; intro heq; rw [heq] at h; exact absurd h.1 (by simp)
    · exact noSqMod_sound p r n h.2 x (by omega)

theorem toNat_mod_of_int {x : Int} {m r : Nat} (hx : 0 ≤ x) (h : x % (m : Int) = (r : Int)) :
    x.toNat % m = r := by
  have h1 : ((x.toNat % m : Nat) : Int) = (x.toNat : Int) % (m : Int) := Int.natCast_emod _ _
  have h2 : (x.toNat : Int) = x := Int.toNat_of_nonneg hx
  rw [h2, h] at h1
  exact Int.ofNat.inj h1

theorem int_mod_of_toNat {n m r : Nat} (h : n % m = r) (hr : r < m) :
    (n : Int) % (m : Int) = (r : Int) % (m : Int) := by
  rw [← Int.natCast_emod, h, ← Int.natCast_emod, Nat.mod_eq_of_lt hr]

/-! ## Section 5: Periodicities (`mod 9`, `mod 13`) and Residue-Class Obstructions -/

theorem pellUV_mod9_period (t : Nat) :
    (pellUV (t + 6)).1 % 9 = (pellUV t).1 % 9 := by
  rw [pellUV_add]
  have h6 : pellPQ 6 = (1351, 780) := by decide
  rw [h6]
  dsimp only
  have h1 : (pellUV t).1 * 1351 + 3 * (pellUV t).2 * 780 =
            (pellUV t).1 + 9 * (150 * (pellUV t).1 + 260 * (pellUV t).2) := by omega
  rw [h1, Int.add_mul_emod_self_left]

theorem pellUV_U_mod9_eq1 {t : Nat} (h : (pellUV t).1 % 9 = 1) :
    t % 6 = 0 ∨ t % 6 = 2 := by
  have hred : ∀ q r, (pellUV (6 * q + r)).1 % 9 = (pellUV r).1 % 9 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have : 6 * (q + 1) + r = (6 * q + r) + 6 := by omega
      rw [this, pellUV_mod9_period, ih]
  have ht : t = 6 * (t / 6) + t % 6 := by omega
  rw [ht, hred] at h
  have hlt : t % 6 < 6 := Nat.mod_lt t (by decide)
  have hcases : t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 := by omega
  rcases hcases with hc | hc | hc | hc | hc | hc
  · exact Or.inl hc
  · rw [hc] at h; exfalso; exact absurd h (by decide)
  · exact Or.inr hc
  · rw [hc] at h; exfalso; exact absurd h (by decide)
  · rw [hc] at h; exfalso; exact absurd h (by decide)
  · rw [hc] at h; exfalso; exact absurd h (by decide)

theorem pellUV_mod13_period (t : Nat) :
    (pellUV (t + 12)).1 % 13 = (pellUV t).1 % 13 := by
  rw [pellUV_add]
  have h12 : pellPQ 12 = (3650401, 2107560) := by decide
  rw [h12]
  dsimp only
  have h1 : (pellUV t).1 * 3650401 + 3 * (pellUV t).2 * 2107560 =
            (pellUV t).1 + 13 * (280800 * (pellUV t).1 + 486360 * (pellUV t).2) := by omega
  rw [h1, Int.add_mul_emod_self_left]

theorem sq_mod_ne_qnr (p r : Nat) (hp : 0 < p)
    (hcheck : ∀ x : Nat, x < p → (x * x) % p ≠ r) (X : Int) :
    (X * X) % (p : Int) ≠ (r : Int) := by
  intro heq
  let x := modNat X p
  have hxlt : x < p := modNat_lt hp X
  have hmod : (X * X) % (p : Int) = (((x * x) % p : Nat) : Int) := by
    rw [Int.mul_emod, ← modNat_eq_emod X hp, ← Int.natCast_mul, Int.natCast_emod]
  rw [hmod] at heq
  have : (x * x) % p = r := by omega
  exact hcheck x hxlt this

theorem not_sq_mod7_3 (X : Int) : (X * X) % 7 ≠ 3 :=
  sq_mod_ne_qnr 7 3 (by decide) (by decide) X

theorem not_sq_mod7_6 (X : Int) : (X * X) % 7 ≠ 6 :=
  sq_mod_ne_qnr 7 6 (by decide) (by decide) X

theorem not_sq_mod13_7 (X : Int) : (X * X) % 13 ≠ 7 :=
  sq_mod_ne_qnr 13 7 (by decide) (by decide) X

theorem not_sq_mod193_102 (X : Int) : (X * X) % 193 ≠ 102 :=
  sq_mod_ne_qnr 193 102 (by decide) (noSqMod_sound 193 102 193 (by decide)) X

theorem elim_t_mod12_eq8 {t : Nat} (ht : t % 12 = 8) (X : Int)
    (hsq : 4 * (pellUV t).1 + 5 = X * X) : False := by
  have hred : ∀ q r, (pellUV (12 * q + r)).1 % 13 = (pellUV r).1 % 13 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have : 12 * (q + 1) + r = (12 * q + r) + 12 := by omega
      rw [this, pellUV_mod13_period, ih]
  have hteq : t = 12 * (t / 12) + 8 := by omega
  have hU13 : (pellUV t).1 % 13 = (pellUV 8).1 % 13 := by rw [hteq, hred]
  have hU8 : (pellUV 8).1 % 13 = 7 := by decide
  have hX13 : (X * X) % 13 = 7 := by
    rw [← hsq]
    have h7 : (pellUV t).1 % 13 = (7 : Int) % 13 := by rw [hU13, hU8]; decide
    rw [emod_linear 4 5 h7]; decide
  exact not_sq_mod13_7 X hX13

/-! ## Section 6: Helper — Pull Out Maximum Power of `2` -/

theorem exists_pow2_odd (n : Nat) (hn : 0 < n) :
    ∃ a r : Nat, r % 2 = 1 ∧ n = 2 ^ a * r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n, hodd, by simp⟩
    · have hev : n % 2 = 0 := by omega
      have hpos : 0 < n / 2 := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨a, r, hr, heq⟩ := ih (n / 2) hlt hpos
      refine ⟨a + 1, r, hr, ?_⟩
      have : n = 2 * (n / 2) := by omega
      rw [this, heq, Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]

/-! ## Section 7: Certificate 1 — `t ≡ 2 (mod 12), t > 2` via `(-39 / P_{2^a}) = -1` -/

theorem pellP_pow2_congr (a : Nat) (ha : 2 ≤ a) :
    (pellPQ (2 ^ a)).1 % 8 = 1 ∧
    (pellPQ (2 ^ a)).1 % 3 = 1 ∧
    (pellPQ (2 ^ a)).1 % 13 = 6 := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases ha2 : a + 1 = 2
    · rw [ha2]; decide
    · have ha' : 2 ≤ a := by omega
      obtain ⟨h8, h3, h13⟩ := ih ha'
      have hexp : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hexp, pellPQ_double]
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · rw [emod_quad2 (b := 1) (by rw [h8]; decide)]; decide
      · rw [emod_quad2 (b := 1) (by rw [h3]; decide)]; decide
      · rw [emod_quad2 (b := 6) (by rw [h13]; decide)]; decide

theorem jacobi_neg39_P_pow2 (a : Nat) (ha : 2 ≤ a) :
    jacobi (-39) (pellPQ (2 ^ a)).1.toNat = -1 := by
  have hpos : 0 ≤ (pellPQ (2 ^ a)).1 := Int.le_trans (by decide) (pellPQ_pos (2 ^ a)).1
  obtain ⟨h8, h3, h13⟩ := pellP_pow2_congr a ha
  let Pn : Nat := (pellPQ (2 ^ a)).1.toNat
  have hPn8 : Pn % 8 = 1 := toNat_mod_of_int hpos h8
  have hPn4 : Pn % 4 = 1 := by clear h8 h3 h13 hpos; omega
  have hPn2 : Pn % 2 = 1 := by clear h8 h3 h13 hpos hPn8; omega
  have hPn3 : Pn % 3 = 1 := toNat_mod_of_int hpos h3
  have hPn13 : Pn % 13 = 6 := toNat_mod_of_int hpos h13
  have hfact : (-39 : Int) = (-1) * (3 * 13) := by decide
  rw [hfact, jacobi_mul_left hPn2, jacobi_mul_left hPn2]
  rw [jacobi_neg_one hPn2, if_pos hPn4]
  have hnot3 : ¬(3 % 4 = 3 ∧ Pn % 4 = 3) := fun h => by rw [hPn4] at h; exact absurd h.2 (by decide)
  have hnot13 : ¬(13 % 4 = 3 ∧ Pn % 4 = 3) := fun h => by rw [hPn4] at h; exact absurd h.2 (by decide)
  have h3_rec : jacobi 3 Pn = jacobi (Pn : Int) 3 := by
    have := jacobi_reciprocity (m := 3) (n := Pn) (by decide) hPn2
    rw [if_neg hnot3, Int.one_mul] at this
    exact this
  have h13_rec : jacobi 13 Pn = jacobi (Pn : Int) 13 := by
    have := jacobi_reciprocity (m := 13) (n := Pn) (by decide) hPn2
    rw [if_neg hnot13, Int.one_mul] at this
    exact this
  rw [h3_rec, h13_rec]
  have hmod3 : jacobi (Pn : Int) 3 = jacobi 1 3 :=
    jacobi_mod (by decide) (int_mod_of_toNat hPn3 (by decide))
  have hmod13 : jacobi (Pn : Int) 13 = jacobi 6 13 :=
    jacobi_mod (by decide) (int_mod_of_toNat hPn13 (by decide))
  rw [hmod3, hmod13, jacobi_prime isPrime_3, jacobi_prime isPrime_13]
  have hj3 : legendre 1 3 = 1 := legendre_one isPrime_3
  have hj13 : legendre 6 13 = -1 := legendre_6_13
  rw [hj3, hj13]; decide

theorem elim_t_mod12_eq2 {t : Nat} (ht : t % 12 = 2) (ht2 : 2 < t) (Y : Int)
    (hsq : 4 * (pellUV t).2 + 5 = Y * Y) : False := by
  -- t - 2 ≥ 12 is divisible by 4, so write t - 2 = 2 * 2^a * r with a ≥ 1, r odd
  have hdiv2 : 0 < (t - 2) / 2 := by omega
  obtain ⟨a, r, hrodd, hfac⟩ := exists_pow2_odd ((t - 2) / 2) hdiv2
  have ha1 : 1 ≤ a := by
    by_cases ha0 : a = 0
    · subst ha0; simp at hfac; omega
    · omega
  have hteq : t = 2 + 2 * 2 ^ a * r := by
    have : t - 2 = 2 * ((t - 2) / 2) := by omega
    rw [Nat.mul_assoc, ← hfac]; omega
  have hVmod := (pellUV_shift_2kr_mod 2 (2 ^ a) r).2
  rw [← hteq, if_neg (by omega)] at hVmod
  have hV2 : (pellUV 2).2 = 11 := by decide
  rw [hV2] at hVmod
  let P := (pellPQ (2 ^ a)).1
  have hPpos : 1 ≤ P := (pellPQ_pos (2 ^ a)).1
  have h4V : (4 * (pellUV t).2 + 5) % P = (-39 : Int) % P := by
    exact emod_linear 4 5 hVmod
  by_cases ha_eq1 : a = 1
  · subst ha_eq1
    have hP2 : P = 7 := by decide
    rw [hP2] at h4V
    have hY7 : (Y * Y) % 7 = 3 := by rw [← hsq, h4V]; decide
    exact not_sq_mod7_3 Y hY7
  · have ha2 : 2 ≤ a := by omega
    let Pn : Nat := P.toNat
    have hPnI : (Pn : Int) = P := Int.toNat_of_nonneg (Int.le_trans (by decide) hPpos)
    have hPn2 : Pn % 2 = 1 := by
      have := (pellP_pow2_congr a ha2).1; omega
    have hsq_mod : (Y * Y) % (Pn : Int) = (-39 : Int) % (Pn : Int) := by
      rw [← hsq, hPnI]; exact h4V
    have hne := jacobi_sq_ne_neg_one hPn2 hsq_mod
    have hval := jacobi_neg39_P_pow2 a ha2
    exact hne hval

/-! ## Section 8: Certificate 2 — `t ≡ 0 (mod 6), t > 0` via `(5 ± 12 Q_{3·2^a} / P_{3·2^a}) = -1` -/

/-- Exact polynomial identity: `48 * P_{2s} - 73 * P_s^2 = (12 Q_s - 5 P_s)(12 Q_s + 5 P_s)`. -/
theorem key_identity_48_73 (s : Nat) :
    48 * (pellPQ (2 * s)).1 - 73 * ((pellPQ s).1 * (pellPQ s).1) =
    (12 * (pellPQ s).2 - 5 * (pellPQ s).1) * (12 * (pellPQ s).2 + 5 * (pellPQ s).1) := by
  rw [pellPQ_double]
  dsimp only
  have hn := pellPQ_norm s
  suffices ∀ P Q : Int, P * P - 3 * (Q * Q) = 1 →
      48 * (2 * P * P - 1) - 73 * (P * P) = (12 * Q - 5 * P) * (12 * Q + 5 * P) from
    this (pellPQ s).1 (pellPQ s).2 hn
  intro P Q hnorm
  have h1 : (12 * Q - 5 * P) * (12 * Q + 5 * P) = 144 * (Q * Q) - 25 * (P * P) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have a1 : 12 * Q * (12 * Q) = 144 * (Q * Q) := by
      rw [Int.mul_assoc, ← Int.mul_assoc Q 12, Int.mul_comm Q 12, Int.mul_assoc, ← Int.mul_assoc 12 12]; rfl
    have a2 : 5 * P * (5 * P) = 25 * (P * P) := by
      rw [Int.mul_assoc, ← Int.mul_assoc P 5, Int.mul_comm P 5, Int.mul_assoc, ← Int.mul_assoc 5 5]; rfl
    have a3 : 12 * Q * (5 * P) = 60 * (P * Q) := by
      rw [Int.mul_assoc, ← Int.mul_assoc Q 5, Int.mul_comm Q 5, Int.mul_assoc, ← Int.mul_assoc 12 5,
          Int.mul_comm Q P]; rfl
    have a4 : 5 * P * (12 * Q) = 60 * (P * Q) := by
      rw [Int.mul_assoc, ← Int.mul_assoc P 12, Int.mul_comm P 12, Int.mul_assoc, ← Int.mul_assoc 5 12]; rfl
    rw [a1, a2, a3, a4]; omega
  have h2 : 48 * (2 * P * P - 1) = 96 * (P * P) - 48 := by
    rw [Int.mul_sub, Int.mul_one, ← Int.mul_assoc 48 (2 * P) P, ← Int.mul_assoc 48 2 P, Int.mul_assoc (48 * 2) P P]; rfl
  rw [h1, h2]
  omega

/-- Congruence tracking for `(P_{3·2^b}, Q_{3·2^b})` modulo `8, 3, 4, 73` for `b ≥ 1`. -/
theorem pellPQ_3pow2_congr (b : Nat) (hb : 1 ≤ b) :
    ((pellPQ (3 * 2 ^ b)).1 % 8 = if b = 1 then 7 else 1) ∧
    (pellPQ (3 * 2 ^ b)).1 % 3 = 1 ∧
    (pellPQ (3 * 2 ^ b)).2 % 4 = 0 ∧
    ((pellPQ (3 * 2 ^ b)).1 % 73 = if b = 1 then 37 else 36) ∧
    ((pellPQ (3 * 2 ^ b)).2 % 73 = if b = 1 then 50 else if b % 2 = 0 then 50 else 23) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hb1 : b = 0
    · subst hb1; decide
    · have hb' : 1 ≤ b := by omega
      obtain ⟨h8, h3, h4, hP73, hQ73⟩ := ih hb'
      have hexp : 3 * 2 ^ (b + 1) = 2 * (3 * 2 ^ b) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, ← Nat.mul_assoc, Nat.mul_comm 3 2, Nat.mul_assoc]
      rw [hexp, pellPQ_double]
      dsimp only
      have hne1 : b + 1 ≠ 1 := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [if_neg hne1]
        by_cases hbe1 : b = 1
        · rw [if_pos hbe1] at h8; rw [emod_quad2 (b := 7) (by rw [h8]; decide)]; decide
        · rw [if_neg hbe1] at h8; rw [emod_quad2 (b := 1) (by rw [h8]; decide)]; decide
      · rw [emod_quad2 (b := 1) (by rw [h3]; decide)]; decide
      · rw [emod_mul_both (b1 := 2 * (pellPQ (3 * 2 ^ b)).1) (b2 := 0) rfl (by rw [h4]; decide)]; simp
      · rw [if_neg hne1]
        by_cases hbe1 : b = 1
        · rw [if_pos hbe1] at hP73; rw [emod_quad2 (b := 37) (by rw [hP73]; decide)]; decide
        · rw [if_neg hbe1] at hP73; rw [emod_quad2 (b := 36) (by rw [hP73]; decide)]; decide
      · rw [if_neg hne1]
        by_cases hbe1 : b = 1
        · subst hbe1
          rw [if_pos rfl] at hP73 hQ73
          have hm1 : (2 * (pellPQ (3 * 2 ^ 1)).1) % 73 = (2 * 37 : Int) % 73 :=
            emod_mul_both rfl (by rw [hP73]; decide)
          rw [emod_mul_both (b2 := 50) hm1 (by rw [hQ73]; decide)]; decide
        · rw [if_neg hbe1] at hP73 hQ73
          have hm1 : (2 * (pellPQ (3 * 2 ^ b)).1) % 73 = (2 * 36 : Int) % 73 :=
            emod_mul_both rfl (by rw [hP73]; decide)
          by_cases hpar : b % 2 = 0
          · have hpar' : ¬ (b + 1) % 2 = 0 := by omega
            rw [if_pos hpar] at hQ73; rw [if_neg hpar']
            rw [emod_mul_both (b2 := 50) hm1 (by rw [hQ73]; decide)]; decide
          · have hpar' : (b + 1) % 2 = 0 := by omega
            rw [if_neg hpar] at hQ73; rw [if_pos hpar']
            rw [emod_mul_both (b2 := 23) hm1 (by rw [hQ73]; decide)]; decide

/-- Pure-integer core of Certificate 2: proves `(5 ± 12 Q_{2s} / P_{2s}) = -1`. -/
theorem jacobi_5_pm_12Q_core (Ps Qs P2s Q2s : Int)
    (hPs_pos : 1 ≤ Ps) (hQs_nn : 0 ≤ Qs) (hP2s_pos : 1 ≤ P2s)
    (hnorm_s : Ps * Ps - 3 * (Qs * Qs) = 1)
    (hnorm_2s : P2s * P2s - 3 * (Q2s * Q2s) = 1)
    (hP2s_eq : P2s = 2 * Ps * Ps - 1)
    (hQ2s_eq : Q2s = 2 * Ps * Qs)
    (hkey : 48 * P2s - 73 * (Ps * Ps) = (12 * Qs - 5 * Ps) * (12 * Qs + 5 * Ps))
    (hs8 : Ps % 8 = 7 ∨ Ps % 8 = 1)
    (hs3 : Ps % 3 = 1) (hs4 : Qs % 4 = 0)
    (hP2s8 : P2s % 8 = 1) (hP2s73 : P2s % 73 = 36)
    (hM73 : (5 * Ps + 12 * Qs) % 73 = 55 ∨ (5 * Ps + 12 * Qs) % 73 = 50 ∨ (5 * Ps + 12 * Qs) % 73 = 18) :
    jacobi (5 + 12 * Q2s) P2s.toNat = -1 ∧ jacobi (5 - 12 * Q2s) P2s.toNat = -1 := by
  let Psn : Nat := Ps.toNat
  let P2sn : Nat := P2s.toNat
  let M : Int := 5 * Ps + 12 * Qs
  have hMpos : 1 ≤ M := by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73; omega
  let Mn : Nat := M.toNat
  have hPsnI : (Psn : Int) = Ps := Int.toNat_of_nonneg (Int.le_trans (by decide) hPs_pos)
  have hP2snI : (P2sn : Int) = P2s := Int.toNat_of_nonneg (Int.le_trans (by decide) hP2s_pos)
  have hMnI : (Mn : Int) = M := Int.toNat_of_nonneg (Int.le_trans (by decide) hMpos)
  have hP2sn_pos : 0 < P2sn := by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73; omega
  have hPsn_pos : 0 < Psn := by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73; omega
  have hMn_pos : 0 < Mn := by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73; omega
  have hP2sn8 : P2sn % 8 = 1 := toNat_mod_of_int (Int.le_trans (by decide) hP2s_pos) hP2s8
  have hP2sn4 : P2sn % 4 = 1 := by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73; omega
  have hP2sn2 : P2sn % 2 = 1 := by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73 hP2sn8; omega
  have hP2sn73 : P2sn % 73 = 36 := toNat_mod_of_int (Int.le_trans (by decide) hP2s_pos) hP2s73
  have hPsn8 : Psn % 8 = 7 ∨ Psn % 8 = 1 := by
    rcases hs8 with h | h
    · exact Or.inl (toNat_mod_of_int (Int.le_trans (by decide) hPs_pos) h)
    · exact Or.inr (toNat_mod_of_int (Int.le_trans (by decide) hPs_pos) h)
  have hPsn2 : Psn % 2 = 1 := by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73 hP2sn8 hP2sn4 hP2sn73; omega
  have hPsn3 : Psn % 3 = 1 := toNat_mod_of_int (Int.le_trans (by decide) hPs_pos) hs3
  have hMn4 : Mn % 4 = Psn % 4 := by
    clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hP2s8 hP2s73 hM73 hP2sn8 hP2sn4 hP2sn2 hP2sn73 hPsn3
    have h4 : M % 4 = Ps % 4 := by
      have hq : Qs = 4 * (Qs / 4) := by omega
      have hM : M = Ps + 4 * (Ps + 12 * (Qs / 4)) := by omega
      rw [hM, Int.add_mul_emod_self_left]
    rw [← hMnI, ← hPsnI] at h4
    have h4' : ((Mn % 4 : Nat) : Int) = ((Psn % 4 : Nat) : Int) := by
      simpa [Int.natCast_emod] using h4
    exact Int.ofNat.inj h4'
  have hMn2 : Mn % 2 = 1 := by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73 hP2sn8 hP2sn4 hP2sn73 hPsn8 hPsn3; omega
  have hMn3 : Mn % 3 = 2 := by
    have h3 : M % 3 = 2 := by
      have hM : M = 5 * Ps + 3 * (4 * Qs) := by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73; omega
      rw [hM, Int.add_mul_emod_self_left, Int.mul_emod, hs3]; decide
    exact toNat_mod_of_int (Int.le_trans (by decide) hMpos) h3
  -- 1. P_s * (5 + 12 * Q_{2s}) ≡ M (mod P_{2s})
  have hcong1 : (Ps * (5 + 12 * Q2s)) % P2s = M % P2s := by
    have hdiff : Ps * (5 + 12 * Q2s) = M + P2s * (12 * Qs) := by
      rw [hQ2s_eq, hP2s_eq, Int.mul_add, Int.sub_mul, Int.one_mul]
      have a1 : Ps * (12 * (2 * Ps * Qs)) = 2 * Ps * Ps * (12 * Qs) := by
        calc Ps * (12 * (2 * Ps * Qs)) = 12 * (Ps * (2 * Ps * Qs)) := by
              rw [← Int.mul_assoc, Int.mul_comm Ps 12, Int.mul_assoc]
          _ = 12 * (2 * Ps * Ps * Qs) := by
              congr 1
              rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm Ps 2, Int.mul_assoc 2 Ps Ps]
          _ = 2 * Ps * Ps * (12 * Qs) := by
              rw [← Int.mul_assoc 12 (2 * Ps * Ps) Qs, Int.mul_comm 12 (2 * Ps * Ps), Int.mul_assoc]
      rw [a1]; exact (by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73 hP2sn8 hP2sn4 hP2sn73 hPsn8 hPsn3 hMn3 hMn4; omega)
    rw [hdiff, Int.add_mul_emod_self_left]
  -- 2. Take Jacobi mod P2sn
  have hjac_mul : jacobi Ps P2sn * jacobi (5 + 12 * Q2s) P2sn = jacobi (Mn : Int) P2sn := by
    rw [← jacobi_mul_left hP2sn2]; exact jacobi_mod hP2sn_pos (by rw [hP2snI, hMnI]; exact hcong1)
  -- 3. jacobi Ps P2sn = jacobi (-1) Psn
  have hjac_Ps : jacobi Ps P2sn = if Psn % 4 = 1 then 1 else -1 := by
    rw [← hPsnI, jacobi_reciprocity hPsn2 hP2sn2, if_neg (fun h => by rw [hP2sn4] at h; exact absurd h.2 (by decide)), Int.one_mul]
    have hmod_neg1 : (P2sn : Int) % (Psn : Int) = (-1 : Int) % (Psn : Int) := by
      rw [hP2snI, hPsnI, hP2s_eq]
      have h2 : 2 * Ps * Ps - 1 = -1 + Ps * (2 * Ps) := by
        have : 2 * Ps * Ps = Ps * (2 * Ps) := Int.mul_comm (2 * Ps) Ps
        rw [this, Int.sub_eq_add_neg, Int.add_comm]
      rw [h2, Int.add_mul_emod_self_left]
    rw [jacobi_mod hPsn_pos hmod_neg1, jacobi_neg_one hPsn2]
  -- 4. jacobi Mn P2sn = jacobi P2sn Mn
  have hjac_M_rec : jacobi (Mn : Int) P2sn = jacobi (P2sn : Int) Mn := by
    rw [jacobi_reciprocity hMn2 hP2sn2, if_neg (fun h => by rw [hP2sn4] at h; exact absurd h.2 (by decide)), Int.one_mul]
  -- 5. (48 * P2s) % M = (73 * Ps^2) % M
  have hcong48 : (48 * (P2sn : Int)) % (Mn : Int) = (73 * ((Psn : Int) * Psn)) % (Mn : Int) := by
    rw [hP2snI, hPsnI, hMnI]
    have hdiff : 48 * P2s = 73 * (Ps * Ps) + M * (12 * Qs - 5 * Ps) := by
      have hMcomm : 12 * Qs + 5 * Ps = M := Int.add_comm (12 * Qs) (5 * Ps)
      have : (12 * Qs - 5 * Ps) * (12 * Qs + 5 * Ps) = M * (12 * Qs - 5 * Ps) := by
        rw [hMcomm, Int.mul_comm]
      rw [this] at hkey
      have hadd := congrArg (· + 73 * (Ps * Ps)) hkey; (try dsimp only at hadd); rw [Int.sub_add_cancel, Int.add_comm] at hadd; exact hadd
    rw [hdiff, Int.add_mul_emod_self_left]
  -- 6. jacobi (Psn^2) Mn = 1 because gcd(Psn, Mn) = 1
  have hjac_Psq : jacobi ((Psn : Int) * Psn) Mn = 1 := by
    rw [jacobi_mul_left hMn2]
    have hcop : ∀ p, IsPrime p → p ∣ Mn → ¬ p ∣ Psn := by
      intro p hp hpM hpP
      have hp_dvd_12Q : (p : Int) ∣ 12 * Qs := by
        have hM_dvd : (p : Int) ∣ M := hMnI ▸ Int.ofNat_dvd.mpr hpM
        have hP_dvd : (p : Int) ∣ Ps := hPsnI ▸ Int.ofNat_dvd.mpr hpP
        have h5P : (p : Int) ∣ 5 * Ps := Int.dvd_trans hP_dvd (Int.dvd_mul_left 5 Ps)
        have : 12 * Qs = M - 5 * Ps := by show 12 * Qs = 5 * Ps + 12 * Qs - 5 * Ps; rw [Int.add_comm (5 * Ps), Int.add_sub_cancel]
        rw [this]; exact Int.dvd_sub hM_dvd h5P
      have hp_ne2 : p ≠ 2 := by intro h2; subst h2; have := Nat.mod_eq_zero_of_dvd hpM; rw [hMn2] at this; exact absurd this (by decide)
      have hp_ne3 : p ≠ 3 := by intro h3; subst h3; have := Nat.mod_eq_zero_of_dvd hpP; rw [hPsn3] at this; exact absurd this (by decide)
      have hp_dvd_Q : p ∣ Qs.toNat := by
        have hdvd12Q : p ∣ 12 * Qs.toNat := by
          have : ((12 * Qs.toNat : Nat) : Int) = 12 * Qs := by rw [Int.natCast_mul, Int.toNat_of_nonneg hQs_nn]; rfl
          exact Int.ofNat_dvd.mp (this ▸ hp_dvd_12Q)
        rcases hp.dvd_mul hdvd12Q with h12 | hQ
        · exfalso
          have hle := Nat.le_of_dvd (by decide) h12
          have hge := hp.1
          have hdiv12 : 12 % p = 0 := Nat.mod_eq_zero_of_dvd h12
          have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 := by
            clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73 hP2sn8 hP2sn4 hP2sn73 hPsn8 hPsn3 hMn3 hMn4 hdiv12
            omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hp_ne2 rfl
          · exact hp_ne3 rfl
          · exact absurd (hp.2 2 (by decide)) (by decide)
          · exact absurd hdiv12 (by decide)
          · exact absurd (hp.2 2 (by decide)) (by decide)
          · exact absurd hdiv12 (by decide)
          · exact absurd hdiv12 (by decide)
          · exact absurd hdiv12 (by decide)
          · exact absurd hdiv12 (by decide)
          · exact absurd hdiv12 (by decide)
          · exact absurd (hp.2 2 (by decide)) (by decide)
        · exact hQ
      have hp1 : (p : Int) ∣ 1 := by
        have hP_dvd : (p : Int) ∣ Ps := hPsnI ▸ Int.ofNat_dvd.mpr hpP
        have hQ_dvd : (p : Int) ∣ Qs := by
          have := Int.ofNat_dvd.mpr hp_dvd_Q
          have hqI : (Qs.toNat : Int) = Qs := Int.toNat_of_nonneg hQs_nn
          rw [hqI] at this; exact this
        rw [← hnorm_s]
        exact Int.dvd_sub (Int.dvd_trans hP_dvd (Int.dvd_mul_right Ps Ps))
          (Int.dvd_trans hQ_dvd (Int.dvd_trans (Int.dvd_mul_right Qs Qs) (Int.dvd_mul_left 3 _)))
      exact hp.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp hp1))
    suffices ∀ n, n % 2 = 1 → (∀ p, IsPrime p → p ∣ n → ¬ p ∣ Psn) →
        jacobi (Psn : Int) n * jacobi (Psn : Int) n = 1 from this Mn hMn2 hcop
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn2 hndvd
      by_cases hn1 : n < 2
      · have : n = 1 := by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73 hP2sn8 hP2sn4 hP2sn73 hPsn8 hPsn3 hMn3 hMn4; omega
        subst this; simp [jacobi_one]
      · have hn2' : 2 ≤ n := by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73 hP2sn8 hP2sn4 hP2sn73 hPsn8 hPsn3 hMn3 hMn4; omega
        let p := minPrimeFactor n
        have hp : IsPrime p := minPrimeFactor_prime hn2'
        obtain ⟨k, hk⟩ := minPrimeFactor_dvd hn2'
        have hk2 : k % 2 = 1 := odd_mul_right (hk ▸ hn2)
        have hkpos : 0 < k := by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73 hP2sn8 hP2sn4 hP2sn73 hPsn8 hPsn3 hMn3 hMn4; omega
        have hklt : k < n := by rw [hk]; exact lt_mul_of_two_le hp.1 hkpos
        have hp_not : ¬ p ∣ Psn := hndvd p hp (minPrimeFactor_dvd hn2')
        have hk_not : ∀ q, IsPrime q → q ∣ k → ¬ q ∣ Psn := fun q hq hqk =>
          hndvd q hq (hk ▸ Nat.dvd_trans hqk (Nat.dvd_mul_left k p))
        have hlp_sq : legendre (Psn : Int) p * legendre (Psn : Int) p = 1 := by
          unfold legendre; dsimp only
          have hmod_ne0 : modNat (Psn : Int) p ≠ 0 := by
            rw [modNat_ofNat]
            intro h0; exact hp_not (Nat.dvd_of_mod_eq_zero h0)
          rw [if_neg hmod_ne0]
          split <;> decide
        rw [hk, jacobi_mul_right (Psn : Int) hp.pos hkpos, jacobi_prime hp]
        have hre : (legendre (Psn : Int) p * jacobi (Psn : Int) k) *
                   (legendre (Psn : Int) p * jacobi (Psn : Int) k) =
                   (legendre (Psn : Int) p * legendre (Psn : Int) p) *
                   (jacobi (Psn : Int) k * jacobi (Psn : Int) k) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (jacobi (Psn : Int) k),
              Int.mul_comm (jacobi (Psn : Int) k) (legendre (Psn : Int) p),
              Int.mul_assoc, ← Int.mul_assoc]
        rw [hre, hlp_sq, ih k hklt hk2 hk_not]; decide
  -- 7. jacobi 48 Mn = jacobi 3 Mn
  have hjac_48 : jacobi 48 Mn = jacobi 3 Mn := by
    have h48 : (48 : Int) = 3 * (4 * 4) := by decide
    have h4sq : jacobi (4 * 4) Mn = 1 := by
      rw [jacobi_mul_left hMn2]
      have h4 : (4 : Int) = 2 * 2 := by decide
      rw [h4, jacobi_mul_left hMn2, jacobi_two hMn2]
      split <;> decide
    rw [h48, jacobi_mul_left hMn2, h4sq, Int.mul_one]
  -- 8. jacobi 73 Mn = 1
  have hjac_73 : jacobi 73 Mn = 1 := by
    change jacobi (73 : Nat) Mn = 1
    rw [jacobi_reciprocity (m := 73) (n := Mn) (by decide) hMn2, if_neg (fun h => absurd h.1 (by decide)), Int.one_mul]
    rw [jacobi_prime isPrime_73]
    rcases hM73 with h55 | h50 | h18
    · rw [legendre_mod (by decide) (Mn : Int) 55 (by rw [hMnI]; change (5 * Ps + 12 * Qs) % 73 = 55 % 73; rw [h55]; decide)]
      exact legendre_sq_eq_one isPrime_73 (by decide) (x := 36) (by decide) (by decide)
    · rw [legendre_mod (by decide) (Mn : Int) 50 (by rw [hMnI]; change (5 * Ps + 12 * Qs) % 73 = 50 % 73; rw [h50]; decide)]
      exact legendre_sq_eq_one isPrime_73 (by decide) (x := 14) (by decide) (by decide)
    · rw [legendre_mod (by decide) (Mn : Int) 18 (by rw [hMnI]; change (5 * Ps + 12 * Qs) % 73 = 18 % 73; rw [h18]; decide)]
      exact legendre_sq_eq_one isPrime_73 (by decide) (x := 23) (by decide) (by decide)
  -- 9. jacobi P2sn Mn = jacobi 3 Mn
  have hjac_P2s_Mn : jacobi (P2sn : Int) Mn = jacobi 3 Mn := by
    have h1 := jacobi_mod (n := Mn) hMn_pos hcong48
    rw [jacobi_mul_left hMn2, jacobi_mul_left hMn2, hjac_48, hjac_Psq, hjac_73, Int.mul_one] at h1
    have h3val : jacobi 3 Mn = 1 ∨ jacobi 3 Mn = -1 := by
      change jacobi (3 : Nat) Mn = 1 ∨ jacobi (3 : Nat) Mn = -1
      rw [jacobi_reciprocity (m := 3) (n := Mn) (by decide) hMn2, jacobi_prime isPrime_3]
      rw [legendre_mod (by decide) (Mn : Int) 2 (int_mod_of_toNat hMn3 (by decide))]
      have hj23 : legendre 2 3 = -1 := by decide
      rw [hj23]; split <;> simp
    rcases h3val with h3v | h3v
    · rw [h3v, Int.one_mul] at h1; rw [h3v, h1]
    · rw [h3v] at h1 ⊢; exact (by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73 hP2sn8 hP2sn4 hP2sn73 hPsn8 hPsn3 hMn3 hMn4; omega)
  -- 10. jacobi Ps P2sn * jacobi 3 Mn = -1
  have hprod_neg1 : jacobi Ps P2sn * jacobi 3 Mn = -1 := by
    change jacobi Ps P2sn * jacobi (3 : Nat) Mn = -1
    rw [hjac_Ps, jacobi_reciprocity (m := 3) (n := Mn) (by decide) hMn2, jacobi_prime isPrime_3]
    rw [legendre_mod (by decide) (Mn : Int) 2 (int_mod_of_toNat hMn3 (by decide))]
    have hj23 : legendre 2 3 = -1 := by decide
    rw [hj23]
    rcases hPsn8 with hs7 | hs1
    · have hp4 : Psn % 4 = 3 := by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73 hP2sn8 hP2sn4 hP2sn73 hPsn3 hMn3; omega
      have hm4 : Mn % 4 = 3 := hMn4.trans hp4
      rw [if_neg (by rw [hp4]; decide), if_pos ⟨rfl, hm4⟩]; decide
    · have hp4 : Psn % 4 = 1 := by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73 hP2sn8 hP2sn4 hP2sn73 hPsn3 hMn3; omega
      have hm4 : Mn % 4 = 1 := hMn4.trans hp4
      rw [if_pos hp4, if_neg (fun h => by rw [hm4] at h; exact absurd h.2 (by decide))]; decide
  -- 11. jacobi (5 + 12 * Q2s) P2sn = -1
  have hplus : jacobi (5 + 12 * Q2s) P2sn = -1 := by
    rw [hjac_M_rec, hjac_P2s_Mn] at hjac_mul
    have hPs_val : jacobi Ps P2sn = 1 ∨ jacobi Ps P2sn = -1 := by
      rw [hjac_Ps]; split <;> simp
    rcases hPs_val with h1 | h1
    · rw [h1, Int.one_mul] at hjac_mul hprod_neg1
      rw [hjac_mul, hprod_neg1]
    · rw [h1] at hjac_mul hprod_neg1; exact (by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73 hP2sn8 hP2sn4 hP2sn73 hPsn8 hPsn3 hMn3 hMn4; omega)
  -- 12. jacobi (5 - 12 * Q2s) P2sn = -1
  have hminus : jacobi (5 - 12 * Q2s) P2sn = -1 := by
    have hprod73 : ((5 + 12 * Q2s) * (5 - 12 * Q2s)) % (P2sn : Int) = 73 % (P2sn : Int) := by
      rw [hP2snI]
      have hexp : (5 + 12 * Q2s) * (5 - 12 * Q2s) = 73 + P2s * (-48 * P2s) := by
        rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
        have a1 : 12 * Q2s * (12 * Q2s) = 144 * (Q2s * Q2s) := by
          rw [Int.mul_assoc, ← Int.mul_assoc Q2s 12, Int.mul_comm Q2s 12, Int.mul_assoc, ← Int.mul_assoc 12 12]; rfl
        have a2 : P2s * (-48 * P2s) = -(48 * (P2s * P2s)) := by
          rw [Int.neg_mul, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm P2s 48, Int.mul_assoc]
        have a3 : 5 * (12 * Q2s) = 12 * Q2s * 5 := Int.mul_comm 5 (12 * Q2s)
        rw [a1, a2, a3]; exact (by clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73 hP2sn8 hP2sn4 hP2sn73 hPsn8 hPsn3 hMn3 hMn4; omega)
      rw [hexp, Int.add_mul_emod_self_left]
    have hjac73_P : jacobi 73 P2sn = 1 := by
      change jacobi (73 : Nat) P2sn = 1
      rw [jacobi_reciprocity (m := 73) (n := P2sn) (by decide) hP2sn2, if_neg (fun h => absurd h.1 (by decide)), Int.one_mul]
      rw [jacobi_prime isPrime_73, legendre_mod (by decide) (P2sn : Int) 36 (int_mod_of_toNat hP2sn73 (by decide))]
      exact legendre_sq_eq_one isPrime_73 (by decide) (x := 6) (by decide) (by decide)
    have hmul := jacobi_mod (n := P2sn) hP2sn_pos hprod73
    rw [jacobi_mul_left hP2sn2, hplus, hjac73_P] at hmul
    clear hnorm_s hP2s_eq hQ2s_eq hkey hs8 hs3 hs4 hP2s8 hP2s73 hM73 hP2sn8 hP2sn4 hP2sn73 hPsn8 hPsn3 hMn3 hMn4; omega
  exact ⟨hplus, hminus⟩

theorem jacobi_5_pm_12Q_3pow2 (a : Nat) (ha : 2 ≤ a) :
    jacobi (5 + 12 * (pellPQ (3 * 2 ^ a)).2) (pellPQ (3 * 2 ^ a)).1.toNat = -1 ∧
    jacobi (5 - 12 * (pellPQ (3 * 2 ^ a)).2) (pellPQ (3 * 2 ^ a)).1.toNat = -1 := by
  let s := 3 * 2 ^ (a - 1)
  have h2s : 3 * 2 ^ a = 2 * s := by
    have ha1 : a = (a - 1) + 1 := by omega
    conv => lhs; rw [ha1, Nat.pow_succ, Nat.mul_comm (2 ^ (a - 1)) 2, ← Nat.mul_assoc,
                     Nat.mul_comm 3 2, Nat.mul_assoc]
  rw [h2s]
  obtain ⟨hs8, hs3, hs4, hsP73, hsQ73⟩ := pellPQ_3pow2_congr (a - 1) (by omega)
  obtain ⟨hk8, _hk3, _hk4, hkP73, _hkQ73⟩ := pellPQ_3pow2_congr a (by omega)
  rw [if_neg (by omega)] at hk8 hkP73
  rw [h2s] at hk8 hkP73
  have hs8' : (pellPQ s).1 % 8 = 7 ∨ (pellPQ s).1 % 8 = 1 := by
    by_cases h1 : a - 1 = 1
    · left; rw [if_pos h1] at hs8; exact hs8
    · right; rw [if_neg h1] at hs8; exact hs8
  have hM73 : (5 * (pellPQ s).1 + 12 * (pellPQ s).2) % 73 = 55 ∨
              (5 * (pellPQ s).1 + 12 * (pellPQ s).2) % 73 = 50 ∨
              (5 * (pellPQ s).1 + 12 * (pellPQ s).2) % 73 = 18 := by
    have hsum : ∀ p0 q0 : Int, (pellPQ s).1 % 73 = p0 % 73 → (pellPQ s).2 % 73 = q0 % 73 →
        (5 * (pellPQ s).1 + 12 * (pellPQ s).2) % 73 = (5 * p0 + 12 * q0) % 73 := by
      intro p0 q0 hp0 hq0
      rw [Int.add_emod, emod_mul_both rfl hp0, emod_mul_both rfl hq0, ← Int.add_emod]
    by_cases h1 : a - 1 = 1
    · rw [if_pos h1] at hsP73 hsQ73
      left; rw [hsum 37 50 (by rw [hsP73]; decide) (by rw [hsQ73]; decide)]; decide
    · rw [if_neg h1] at hsP73 hsQ73
      by_cases hpar : (a - 1) % 2 = 0
      · rw [if_pos hpar] at hsQ73
        right; left; rw [hsum 36 50 (by rw [hsP73]; decide) (by rw [hsQ73]; decide)]; decide
      · rw [if_neg hpar] at hsQ73
        right; right; rw [hsum 36 23 (by rw [hsP73]; decide) (by rw [hsQ73]; decide)]; decide
  exact jacobi_5_pm_12Q_core (pellPQ s).1 (pellPQ s).2 (pellPQ (2 * s)).1 (pellPQ (2 * s)).2
    (pellPQ_pos s).1 (pellPQ_pos s).2 (pellPQ_pos (2 * s)).1
    (pellPQ_norm s) (pellPQ_norm (2 * s))
    (congrArg Prod.fst (pellPQ_double s)) (congrArg Prod.snd (pellPQ_double s))
    (key_identity_48_73 s) hs8' hs3 hs4 hk8 hkP73 hM73

theorem elim_t_mod6_eq0 {t : Nat} (ht : t % 6 = 0) (ht0 : 0 < t) (X : Int)
    (hsq : 4 * (pellUV t).1 + 5 = X * X) : False := by
  have hdiv3 : 0 < t / 3 := by omega
  obtain ⟨a, r, hrodd, hfac⟩ := exists_pow2_odd (t / 3) hdiv3
  have ha1 : 1 ≤ a := by
    by_cases ha0 : a = 0
    · subst ha0; simp at hfac; omega
    · omega
  have hteq : t = (3 * 2 ^ a) * r := by
    have : t = 3 * (t / 3) := by omega
    rw [this, hfac, Nat.mul_assoc]
  let k := 3 * 2 ^ a
  have hUmod := pellUV_odd_mult_k_mod k r hrodd
  rw [← hteq] at hUmod
  let P := (pellPQ k).1
  let Q := (pellPQ k).2
  have h4U : (4 * (pellUV t).1 + 5) % P = (5 + 12 * Q) % P ∨
             (4 * (pellUV t).1 + 5) % P = (5 - 12 * Q) % P := by
    have hstep : ∀ c : Int, (pellUV t).1 % P = c % P →
        (4 * (pellUV t).1 + 5) % P = (4 * c + 5) % P := by
      intro c hc
      exact emod_linear 4 5 hc
    rcases hUmod with hpos | hneg
    · left
      have := hstep (3 * Q) hpos
      have heq : 4 * (3 * Q) + 5 = 5 + 12 * Q := by omega
      rw [heq] at this; exact this
    · right
      have := hstep (-(3 * Q)) hneg
      have heq : 4 * (-(3 * Q)) + 5 = 5 - 12 * Q := by omega
      rw [heq] at this; exact this
  by_cases ha_eq1 : a = 1
  · -- k = 6, P_6 = 1351 = 7 * 193, Q_6 = 780
    have hk6 : k = 6 := by simp [k, ha_eq1]
    have hP6 : P = 1351 := by show (pellPQ k).1 = 1351; rw [hk6]; decide
    have hQ6 : Q = 780 := by show (pellPQ k).2 = 780; rw [hk6]; decide
    rw [hP6, hQ6] at h4U
    rcases h4U with hplus | hminus
    · -- mod 7: 1351 = 7 * 193, (5 + 12*780) % 7 = 6 (QNR mod 7)
      have hX7 : (X * X) % 7 = 6 := by
        rw [← hsq]
        have hdvd : (1351 : Int) ∣ (4 * (pellUV t).1 + 5 - (5 + 12 * 780)) :=
          Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hplus, Int.sub_self, Int.zero_emod])
        obtain ⟨c, hc⟩ := hdvd
        have h1 : 4 * (pellUV t).1 + 5 = (5 + 12 * 780) + 7 * (193 * c) := by
          have h1351 : (1351 : Int) * c = 7 * (193 * c) := by rw [← Int.mul_assoc]; rfl
          have hadd := congrArg (· + (5 + 12 * 780)) hc
          (try dsimp only at hadd)
          rw [Int.sub_add_cancel, h1351, Int.add_comm (7 * (193 * c))] at hadd
          exact hadd
        rw [h1, Int.add_mul_emod_self_left]; decide
      exact not_sq_mod7_6 X hX7
    · -- mod 193: 1351 = 193 * 7, (5 - 12*780) % 193 = 102 (QNR mod 193)
      have hX193 : (X * X) % 193 = 102 := by
        rw [← hsq]
        have hdvd : (1351 : Int) ∣ (4 * (pellUV t).1 + 5 - (5 - 12 * 780)) :=
          Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hminus, Int.sub_self, Int.zero_emod])
        obtain ⟨c, hc⟩ := hdvd
        have h1 : 4 * (pellUV t).1 + 5 = (5 - 12 * 780) + 193 * (7 * c) := by
          have h1351 : (1351 : Int) * c = 193 * (7 * c) := by rw [← Int.mul_assoc]; rfl
          have hadd := congrArg (· + (5 - 12 * 780)) hc
          (try dsimp only at hadd)
          rw [Int.sub_add_cancel, h1351, Int.add_comm (193 * (7 * c))] at hadd
          exact hadd
        rw [h1, Int.add_mul_emod_self_left]; decide
      exact not_sq_mod193_102 X hX193
  · have ha2 : 2 ≤ a := by omega
    have hPpos : 1 ≤ P := (pellPQ_pos k).1
    let Pn : Nat := P.toNat
    have hPnI : (Pn : Int) = P := Int.toNat_of_nonneg (Int.le_trans (by decide) hPpos)
    have hPn2 : Pn % 2 = 1 := by
      have h8 := (pellPQ_3pow2_congr a (by omega)).1
      rw [if_neg (by omega)] at h8
      have hPn8 : Pn % 8 = 1 := toNat_mod_of_int (Int.le_trans (by decide) hPpos) h8
      clear ht hrodd h8 h4U hUmod; omega
    obtain ⟨hj_plus, hj_minus⟩ := jacobi_5_pm_12Q_3pow2 a ha2
    rcases h4U with hplus | hminus
    · have hsq_mod : (X * X) % (Pn : Int) = (5 + 12 * Q) % (Pn : Int) := by
        rw [← hsq, hPnI]; exact hplus
      exact jacobi_sq_ne_neg_one hPn2 hsq_mod hj_plus
    · have hsq_mod : (X * X) % (Pn : Int) = (5 - 12 * Q) % (Pn : Int) := by
        rw [← hsq, hPnI]; exact hminus
      exact jacobi_sq_ne_neg_one hPn2 hsq_mod hj_minus

/-! ## Section 9: Main Unconditional Theorem for `k = 4` -/

/-- **Erdős Problem #677 for `k = 4` (100% Unconditional):**
    For all natural numbers `m, n` with `m ≥ n + 4` (in fact even `m ≥ n + 2`),
    `lcm(m+1, m+2, m+3, m+4) ≠ lcm(n+1, n+2, n+3, n+4)`. -/
theorem erdos_677_k4_strong (m n : Nat) (hmn : m ≥ n + 2) : L4 m ≠ L4 n := by
  intro heq
  obtain ⟨_hm3, hU9, hPell, hsqX, hsqY⟩ := k4_reduction (by omega : n < m) heq
  let U : Nat := m * m + 5 * m + 5
  let V : Nat := n * n + 5 * n + 5
  obtain ⟨t, ht⟩ := pellUV_complete U V (by omega) (by omega) hPell
  have hUt : (pellUV t).1 = (U : Int) := congrArg Prod.fst ht
  have hVt : (pellUV t).2 = (V : Int) := congrArg Prod.snd ht
  have hUt9 : (pellUV t).1 % 9 = 1 := by rw [hUt]; omega
  rcases pellUV_U_mod9_eq1 hUt9 with ht0 | ht2
  · by_cases htz : t = 0
    · subst htz
      have : (pellUV 0).1 = 1 := rfl
      omega
    · exact elim_t_mod6_eq0 ht0 (by omega) ((2 * m + 5 : Nat) : Int) (by rw [hUt]; exact hsqX)
  · by_cases ht2_eq : t = 2
    · subst ht2_eq
      have hU2 : (pellUV 2).1 = 19 := by decide
      have hV2 : (pellUV 2).2 = 11 := by decide
      have hUm : m * m + 5 * m + 5 = 19 := by omega
      have hVn : n * n + 5 * n + 5 = 11 := by omega
      have hm_le : m ≤ 2 := by
        by_cases h : m ≤ 2
        · exact h
        · exfalso
          have h3 : 3 ≤ m := by omega
          have : 9 ≤ m * m := Nat.mul_le_mul h3 h3
          omega
      have hn_ge : 1 ≤ n := by
        by_cases h : 1 ≤ n
        · exact h
        · exfalso; have hn0 : n = 0 := by omega
          rw [hn0] at hVn; exact absurd hVn (by decide)
      omega
    · have ht12 : t % 12 = 2 ∨ t % 12 = 8 := by omega
      rcases ht12 with h12_2 | h12_8
      · exact elim_t_mod12_eq2 h12_2 (by omega) ((2 * n + 5 : Nat) : Int) (by rw [hVt]; exact hsqY)
      · exact elim_t_mod12_eq8 h12_8 ((2 * m + 5 : Nat) : Int) (by rw [hUt]; exact hsqX)

theorem erdos_677_k4 (m n : Nat) (hmn : m ≥ n + 4) : L4 m ≠ L4 n :=
  erdos_677_k4_strong m n (by omega)

end Erdos677K3K4
