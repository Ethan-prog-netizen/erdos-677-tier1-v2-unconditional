/-!
# Self-Contained Legendre and Jacobi Symbols with Quadratic Reciprocity

Pure Lean 4.14.0 (`Init`-only, zero `sorry`, zero custom axioms, zero `native_decide`).
Proves:
- Fermat's Little Theorem via the Freshman's Dream `(a + 1)^p ≡ a^p + 1 (mod p)`
- Legendre symbol via Euler's criterion, multiplicativity, soundness for squares
- First Supplement `(-1 / p)`
- Gauss's Lemma and Second Supplement `(2 / p)`
- Eisenstein's Lemma and Quadratic Reciprocity for odd primes
- Jacobi symbol for odd positive integers: multiplicativity in both arguments,
  modularity, soundness for squares, First & Second Supplements, and Quadratic Reciprocity.
-/

namespace Erdos677K3K4

/-! ## Section 1: Basic Primality and Divisibility -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1
theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
theorem IsPrime.ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 := Nat.ne_of_gt hp.pos
theorem IsPrime.ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by have := hp.1; omega

theorem odd_mul_left {a b : Nat} (h : (a * b) % 2 = 1) : a % 2 = 1 := by
  rw [Nat.mul_mod] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> simp [ha] at h
  exact ha

theorem odd_mul_right {a b : Nat} (h : (a * b) % 2 = 1) : b % 2 = 1 := by
  rw [Nat.mul_comm] at h; exact odd_mul_left h

theorem lt_mul_of_two_le {p k : Nat} (hp : 2 ≤ p) (hk : 0 < k) : k < p * k := by
  have h1 : 1 * k < p * k := Nat.mul_lt_mul_of_pos_right (by omega) hk
  simpa using h1

theorem pow_mod_eq (a k p : Nat) : (a % p) ^ k % p = a ^ k % p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

theorem pred_sq_mod {p : Nat} (hp : 2 ≤ p) : ((p - 1) * (p - 1)) % p = 1 := by
  have hsq : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
    have h1 : (p - 1) * (p - 1) + 2 * p = p * p + 1 := by
      have h2 : (p - 1) + 1 = p := by omega
      have h3 : ((p - 1) + 1) * ((p - 1) + 1) = (p - 1) * (p - 1) + 2 * (p - 1) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      rw [h2] at h3
      omega
    have h4 : p * (p - 2) + 2 * p = p * p := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_comm p 2]
      have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp
      omega
    omega
  rw [hsq, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

/-- Smallest divisor `≥ 2` of `n` (computed via bounded search). -/
def minDivAux (n d fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 =>
    if d * d > n then n
    else if n % d = 0 then d
    else minDivAux n (d + 1) fuel'

def minPrimeFactor (n : Nat) : Nat :=
  if n < 2 then n else minDivAux n 2 n

theorem minDivAux_dvd (n d fuel : Nat) (hd : 2 ≤ d) : minDivAux n d fuel ∣ n := by
  induction fuel generalizing d with
  | zero => exact Nat.dvd_refl n
  | succ f ih =>
    simp only [minDivAux]
    split
    · exact Nat.dvd_refl n
    · split
      · rename_i hmod
        exact Nat.dvd_of_mod_eq_zero hmod
      · exact ih (d + 1) (by omega)

theorem minDivAux_ge (n d fuel : Nat) (hd : 2 ≤ d) (hn : d ≤ n) : d ≤ minDivAux n d fuel := by
  induction fuel generalizing d with
  | zero => exact hn
  | succ f ih =>
    simp only [minDivAux]
    split
    · exact hn
    · split
      · exact Nat.le_refl d
      · by_cases h1 : d + 1 ≤ n
        · exact Nat.le_trans (Nat.le_succ d) (ih (d + 1) (by omega) h1)
        · have : d = n := by omega
          subst this
          rename_i hgt hmod
          simp at hmod

theorem minDivAux_no_small_div (n d fuel : Nat) (hd : 2 ≤ d) (hfuel : n ≤ d + fuel)
    (hprev : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n) :
    ∀ k, 2 ≤ k → k < minDivAux n d fuel → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    intro k hk1 hk2 hkdvd
    simp only [minDivAux] at hk2
    exact hprev k hk1 (by omega) hkdvd
  | succ f ih =>
    simp only [minDivAux]
    split
    · rename_i hgt
      intro k hk1 hk2 hkdvd
      by_cases hkd : k < d
      · exact hprev k hk1 hkd hkdvd
      · have hge : d ≤ k := by omega
        obtain ⟨q, hq⟩ := hkdvd
        have hqpos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hqpos
          · simp at hq; omega
          · exact hqpos
        have hqge2 : 2 ≤ q := by
          rcases Nat.eq_or_lt_of_le hqpos with hq1 | hq2
          · rw [← hq1, Nat.mul_one] at hq; omega
          · exact hq2
        by_cases hqd : q < d
        · exact hprev q hqge2 hqd ⟨k, by rw [Nat.mul_comm]; exact hq⟩
        · have : d * d ≤ k * q := Nat.mul_le_mul hge (by omega)
          rw [← hq] at this
          omega
    · split
      · exact hprev
      · rename_i hnotgt hmod
        apply ih (d + 1) (by omega) (by omega)
        intro k hk1 hk2 hkdvd
        by_cases hkd : k < d
        · exact hprev k hk1 hkd hkdvd
        · have hkeq : k = d := by omega
          subst hkeq
          exact hmod (Nat.mod_eq_zero_of_dvd hkdvd)

theorem minPrimeFactor_dvd {n : Nat} (hn : 2 ≤ n) : minPrimeFactor n ∣ n := by
  unfold minPrimeFactor
  rw [if_neg (by omega)]
  exact minDivAux_dvd n 2 n (by omega)

theorem minPrimeFactor_prime {n : Nat} (hn : 2 ≤ n) : IsPrime (minPrimeFactor n) := by
  unfold minPrimeFactor
  rw [if_neg (by omega)]
  have hge : 2 ≤ minDivAux n 2 n := minDivAux_ge n 2 n (by omega) hn
  have hno := minDivAux_no_small_div n 2 n (by omega) (by omega) (fun k hk1 hk2 => by omega)
  refine ⟨hge, fun d hdvd => ?_⟩
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · have hd2 : 2 ≤ d := by omega
    have hdle : d ≤ minDivAux n 2 n := Nat.le_of_dvd (by omega) hdvd
    by_cases hdeq : d = minDivAux n 2 n
    · exact Or.inr hdeq
    · exfalso
      have hdn : d ∣ n := Nat.dvd_trans hdvd (minDivAux_dvd n 2 n (by omega))
      exact hno d hd2 (by omega) hdn

theorem minPrimeFactor_eq_self {p : Nat} (hp : IsPrime p) : minPrimeFactor p = p := by
  have hdvd := minPrimeFactor_dvd hp.1
  have hpr := minPrimeFactor_prime hp.1
  rcases hp.2 _ hdvd with h1 | h2
  · exact absurd h1 hpr.ne_one
  · exact h2

/-- Bezout's identity on `Nat` via Euclidean descent: `gcd a b ∣ c` when `a*x = b*y + c`. -/
theorem bezout_nat (a b : Nat) : ∃ x y : Int, (Nat.gcd a b : Int) = a * x + b * y := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb
      exact ⟨1, 0, by simp⟩
    · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      obtain ⟨x, y, hxy⟩ := ih (a % b) hlt b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd, hxy]
      have hdiv : (a : Int) = (b : Int) * (a / b : Nat) + ((a % b : Nat) : Int) := by
        have := Nat.div_add_mod a b
        omega
      refine ⟨y, x - (a / b : Nat) * y, ?_⟩
      have h1 : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * (a / b : Nat) := by omega
      rw [h1, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
      omega

theorem coprime_dvd_mul_right {p a b : Nat} (hcop : Nat.gcd p a = 1) (hdvd : p ∣ a * b) : p ∣ b := by
  obtain ⟨x, y, hxy⟩ := bezout_nat p a
  rw [hcop] at hxy
  obtain ⟨k, hk⟩ := hdvd
  have h1 : (b : Int) = (p : Int) * ((b : Int) * x + (k : Int) * y) := by
    have hxy' : (1 : Int) = (p : Int) * x + (a : Int) * y := hxy
    have hmul : (b : Int) * 1 = (b : Int) * ((p : Int) * x + (a : Int) * y) := by
      rw [← hxy']
    have hab : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
      have : ((a * b : Nat) : Int) = ((p * k : Nat) : Int) := congrArg Int.ofNat hk
      simpa using this
    calc (b : Int) = (b : Int) * 1 := (Int.mul_one _).symm
      _ = (b : Int) * ((p : Int) * x + (a : Int) * y) := hmul
      _ = (b : Int) * ((p : Int) * x) + (b : Int) * ((a : Int) * y) := Int.mul_add _ _ _
      _ = (p : Int) * ((b : Int) * x) + ((a : Int) * (b : Int)) * y := by
            have h1 : (b : Int) * ((p : Int) * x) = (p : Int) * ((b : Int) * x) := by
              rw [← Int.mul_assoc, Int.mul_comm (b : Int) (p : Int), Int.mul_assoc]
            have h2 : (b : Int) * ((a : Int) * y) = ((a : Int) * (b : Int)) * y := by
              rw [← Int.mul_assoc, Int.mul_comm (b : Int) (a : Int)]
            rw [h1, h2]
      _ = (p : Int) * ((b : Int) * x) + ((p : Int) * (k : Int)) * y := by rw [hab]
      _ = (p : Int) * ((b : Int) * x) + (p : Int) * ((k : Int) * y) := by rw [Int.mul_assoc]
      _ = (p : Int) * ((b : Int) * x + (k : Int) * y) := (Int.mul_add _ _ _).symm
  have h2 : (p : Int) ∣ (b : Int) := ⟨(b : Int) * x + (k : Int) * y, h1⟩
  exact Int.ofNat_dvd.mp h2

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hdvd with h1 | h2
  · exact Or.inr (coprime_dvd_mul_right h1 h)
  · left
    rw [← h2]
    exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp at h
    exact absurd h hp.ne_one
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact ih h1
    · exact h2

theorem IsPrime.coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (h : ¬ p ∣ a) : Nat.gcd p a = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | h2
  · exact h1
  · exfalso; apply h; rw [← h2]; exact Nat.gcd_dvd_right p a

/-! ## Section 2: Fermat's Little Theorem via Binomial Coefficients -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_gt (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose, ih k' (by omega), ih (k' + 1) (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, ih, choose_gt n (n + 1) (Nat.lt_succ_self n)]

theorem choose_mul_eq (n k : Nat) : (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => simp [choose, choose_gt]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [choose]
      have h1 : choose n 1 = n := by
        clear ih
        induction n with
        | zero => rfl
        | succ m ihm => simp [choose, ihm]; omega
      change 1 * (1 + (1 + choose n 1)) = (n + 2) * 1
      omega
    | succ k' =>
      have hstep : choose (n + 2) (k' + 2) = choose (n + 1) (k' + 1) + choose (n + 1) (k' + 2) := rfl
      rw [hstep, Nat.mul_add]
      have ih1 := ih k'
      have ih2 := ih (k' + 1)
      have hleft : (k' + 2) * choose (n + 1) (k' + 1) =
                   choose (n + 1) (k' + 1) + (k' + 1) * choose (n + 1) (k' + 1) := by
        have : k' + 2 = (k' + 1) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]; omega
      rw [hleft, ih1, ih2]
      have hcho : choose (n + 1) (k' + 1) = choose n k' + choose n (k' + 1) := rfl
      rw [hcho]
      have h2 : (n + 2) * (choose n k' + choose n (k' + 1)) =
                (n + 1) * choose n k' + choose n k' + ((n + 1) * choose n (k' + 1) + choose n (k' + 1)) := by
        have hstep1 : (n + 2) * (choose n k' + choose n (k' + 1)) =
                      (n + 2) * choose n k' + (n + 2) * choose n (k' + 1) := Nat.mul_add _ _ _
        have hstep2 : ∀ x, (n + 2) * x = (n + 1) * x + x := fun x => by
          have : n + 2 = (n + 1) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        rw [hstep1, hstep2, hstep2]
      have hstep3 : n + 1 + 1 = n + 2 := rfl
      rw [hstep3, h2]; omega

theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk1 : 0 < k) (hk2 : k < p) :
    p ∣ choose p k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
  obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hmul := choose_mul_eq p' k'
  have hp'' : p' + 1 = p := hp'.symm
  rw [hp''] at hmul
  have hdvd : p ∣ (k' + 1) * choose p (k' + 1) := ⟨choose p' k', hmul⟩
  rcases hp.dvd_mul hdvd with h1 | h2
  · exfalso
    have := Nat.le_of_dvd hk1 h1
    omega
  · exact h2

/-- Sum of `f 0 + f 1 + ... + f (n - 1)`. -/
def natSum (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n' + 1 => natSum n' f + f n'

theorem natSum_add (n : Nat) (f g : Nat → Nat) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum, ih]; omega

theorem natSum_mul_left (n c : Nat) (f : Nat → Nat) :
    natSum n (fun i => c * f i) = c * natSum n f := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp only [natSum, ih, Nat.mul_add]

theorem natSum_dvd {p n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → p ∣ f i) :
    p ∣ natSum n f := by
  induction n with
  | zero => exact Nat.dvd_zero p
  | succ n ih =>
    simp only [natSum]
    exact Nat.dvd_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem binomial_thm (a n : Nat) :
    (a + 1) ^ n = natSum (n + 1) (fun k => choose n k * a ^ k) := by
  induction n with
  | zero => simp [natSum, choose]
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one]
    have hmul_a : natSum (n + 1) (fun k => choose n k * a ^ k) * a =
                  natSum (n + 1) (fun k => choose n k * a ^ (k + 1)) := by
      clear ih
      induction (n + 1) with
      | zero => simp [natSum]
      | succ m ihm =>
        simp only [natSum, Nat.add_mul, ihm, Nat.mul_assoc, ← Nat.pow_succ]
    rw [hmul_a]
    -- Re-index: natSum (n+2) (choose (n+1) k * a^k)
    have hsplit : ∀ m, natSum (m + 1) (fun k => choose (n + 1) k * a ^ k) =
        1 + natSum m (fun k => choose n k * a ^ (k + 1)) +
        natSum m (fun k => choose n (k + 1) * a ^ (k + 1)) := by
      intro m
      induction m with
      | zero => simp [natSum, choose]
      | succ m ihm =>
        change natSum (m + 1) (fun k => choose (n + 1) k * a ^ k) + choose (n + 1) (m + 1) * a ^ (m + 1) = _
        rw [ihm]
        simp only [natSum]
        have hch : choose (n + 1) (m + 1) = choose n m + choose n (m + 1) := rfl
        rw [hch, Nat.add_mul]
        omega
    rw [hsplit (n + 1)]
    have hshift : natSum (n + 1) (fun k => choose n k * a ^ k) =
                  1 + natSum n (fun k => choose n (k + 1) * a ^ (k + 1)) := by
      clear ih hmul_a hsplit
      suffices ∀ m, natSum (m + 1) (fun k => choose n k * a ^ k) =
                    1 + natSum m (fun k => choose n (k + 1) * a ^ (k + 1)) from this n
      intro m
      induction m with
      | zero => simp [natSum, choose]
      | succ m ihm =>
        change natSum (m + 1) (fun k => choose n k * a ^ k) + choose n (m + 1) * a ^ (m + 1) = _
        rw [ihm]; simp only [natSum]; omega
    rw [hshift]
    have hlast : choose n (n + 1) = 0 := choose_gt n (n + 1) (Nat.lt_succ_self n)
    have htail : natSum (n + 1) (fun k => choose n (k + 1) * a ^ (k + 1)) =
                 natSum n (fun k => choose n (k + 1) * a ^ (k + 1)) := by
      simp only [natSum, hlast, Nat.zero_mul, Nat.add_zero]
    rw [htail]
    omega

theorem freshman_dream {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  rw [binomial_thm]
  have h1 : natSum (p + 1) (fun k => choose p k * a ^ k) =
            natSum p (fun k => choose p k * a ^ k) + a ^ p := by
    simp only [natSum, choose_self, Nat.one_mul]
  rw [h1]
  have h2 : natSum p (fun k => choose p k * a ^ k) =
            1 + natSum (p - 1) (fun k => choose p (k + 1) * a ^ (k + 1)) := by
    have hgen : ∀ m, natSum (m + 1) (fun k => choose p k * a ^ k) =
                     1 + natSum m (fun k => choose p (k + 1) * a ^ (k + 1)) := by
      intro m
      induction m with
      | zero => simp [natSum, choose]
      | succ m ihm =>
        change natSum (m + 1) (fun k => choose p k * a ^ k) + choose p (m + 1) * a ^ (m + 1) = _
        rw [ihm]; simp only [natSum]; omega
    have hpeq : (p - 1) + 1 = p := by have := hp.pos; omega
    have h := hgen (p - 1)
    rw [hpeq] at h
    exact h
  rw [h2]
  have hdvd : p ∣ natSum (p - 1) (fun k => choose p (k + 1) * a ^ (k + 1)) := by
    apply natSum_dvd
    intro i hi
    exact Nat.dvd_trans (prime_dvd_choose hp (by omega) (by omega)) (Nat.dvd_mul_right _ _)
  obtain ⟨q, hq⟩ := hdvd
  rw [hq]
  have : 1 + p * q + a ^ p = (a ^ p + 1) + p * q := by omega
  rw [this, Nat.add_mul_mod_self_left]

theorem fermat_pow_p {p : Nat} (hp : IsPrime p) (a : Nat) : a ^ p % p = a % p := by
  induction a with
  | zero =>
    rw [Nat.zero_pow hp.pos]
  | succ a ih =>
    rw [freshman_dream hp a, Nat.add_mod, ih, ← Nat.add_mod]

theorem fermat_little {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    a ^ (p - 1) % p = 1 := by
  have h1 : a ^ p % p = a % p := fermat_pow_p hp a
  have h2 : a ^ p = a * a ^ (p - 1) := by
    have : p = (p - 1) + 1 := by have := hp.pos; omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  rw [h2] at h1
  have hdvd : p ∣ a * (a ^ (p - 1) - 1) := by
    have hpos : 1 ≤ a ^ (p - 1) := by
      have hapos : 0 < a := by
        rcases Nat.eq_zero_or_pos a with rfl | hpos
        · simp at ha
        · exact hpos
      exact Nat.pow_pos hapos
    have hsub : a * (a ^ (p - 1) - 1) + a = a * a ^ (p - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have : a ≤ a * a ^ (p - 1) := Nat.le_mul_of_pos_right a hpos
      omega
    have hmod0 : (a * (a ^ (p - 1) - 1)) % p = 0 := by
      have : (a * (a ^ (p - 1) - 1) + a) % p = a % p := by rw [hsub]; exact h1
      rw [Nat.add_mod] at this
      have hlt1 : (a * (a ^ (p - 1) - 1)) % p < p := Nat.mod_lt _ hp.pos
      have hlt2 : a % p < p := Nat.mod_lt _ hp.pos
      by_cases hsum : (a * (a ^ (p - 1) - 1)) % p + a % p < p
      · rw [Nat.mod_eq_of_lt hsum] at this; omega
      · have hge : p ≤ (a * (a ^ (p - 1) - 1)) % p + a % p := by omega
        have hlt3 : (a * (a ^ (p - 1) - 1)) % p + a % p - p < p := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt3] at this
        omega
    exact Nat.dvd_of_mod_eq_zero hmod0
  rcases hp.dvd_mul hdvd with ha' | hres
  · exact absurd (Nat.mod_eq_zero_of_dvd ha') ha
  · have hpos : 1 ≤ a ^ (p - 1) := by
      have hapos : 0 < a := by
        rcases Nat.eq_zero_or_pos a with rfl | hpos
        · simp at ha
        · exact hpos
      exact Nat.pow_pos hapos
    obtain ⟨k, hk⟩ := hres
    have : a ^ (p - 1) = 1 + p * k := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]

/-! ## Section 3: Legendre Symbol and Euler's Criterion -/

/-- Normalize an integer `a` into `0 ≤ r < p`. -/
def modNat (a : Int) (p : Nat) : Nat :=
  (a % (p : Int)).toNat

theorem modNat_lt {p : Nat} (hp : 0 < p) (a : Int) : modNat a p < p := by
  unfold modNat
  have h1 : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have h2 : a % (p : Int) < (p : Int) := Int.emod_lt_of_pos a (by omega)
  omega

theorem modNat_eq_emod (a : Int) {p : Nat} (hp : 0 < p) :
    (modNat a p : Int) = a % (p : Int) := by
  unfold modNat
  have h1 : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  omega

theorem modNat_ofNat (a p : Nat) : modNat (a : Int) p = a % p := by
  unfold modNat
  have : ((a : Int) % (p : Int)) = ((a % p : Nat) : Int) := by
    exact (Int.natCast_emod a p).symm
  rw [this]
  exact Int.toNat_natCast (a % p)

theorem modNat_mul (a b : Int) {p : Nat} (hp : 0 < p) :
    modNat (a * b) p = (modNat a p * modNat b p) % p := by
  have h1 : ((modNat (a * b) p : Nat) : Int) = (a * b) % (p : Int) := modNat_eq_emod (a * b) hp
  have h2 : (((modNat a p * modNat b p) % p : Nat) : Int) =
            ((modNat a p : Int) * (modNat b p : Int)) % (p : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul]
  rw [modNat_eq_emod a hp, modNat_eq_emod b hp, ← Int.mul_emod] at h2
  omega

/-- Legendre symbol `(a / p)` defined via Euler's criterion for odd prime `p`. -/
def legendre (a : Int) (p : Nat) : Int :=
  let r := modNat a p
  if r = 0 then 0
  else if r ^ ((p - 1) / 2) % p = 1 then 1
  else -1

theorem euler_dichotomy {p a : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (ha : a % p ≠ 0) :
    a ^ ((p - 1) / 2) % p = 1 ∨ a ^ ((p - 1) / 2) % p = p - 1 := by
  let x := a ^ ((p - 1) / 2) % p
  have hxlt : x < p := Nat.mod_lt _ hp.pos
  have hx2 : (x * x) % p = 1 := by
    have : x * x % p = (a ^ ((p - 1) / 2) * a ^ ((p - 1) / 2)) % p := by
      simp only [x, Nat.mul_mod, Nat.mod_mod]
    rw [this, ← Nat.pow_add]
    have hexp : (p - 1) / 2 + (p - 1) / 2 = p - 1 := by omega
    rw [hexp]
    exact fermat_little hp ha
  have hxpos : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with hx0 | hpos
    · rw [hx0, Nat.zero_mul, Nat.zero_mod] at hx2; omega
    · exact hpos
  have hdvd : p ∣ (x - 1) * (x + 1) := by
    have hmul : (x - 1) * (x + 1) = x * x - 1 := by
      rw [Nat.mul_add, Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_one]
      have : x ≤ x * x := Nat.le_mul_of_pos_right x hxpos
      omega
    rw [hmul]
    have h1 : 1 ≤ x * x := Nat.mul_le_mul hxpos hxpos
    have hmod0 : (x * x - 1) % p = 0 := by
      have : ((x * x - 1) + 1) % p = 1 := by rw [Nat.sub_add_cancel h1]; exact hx2
      rw [Nat.add_mod, Nat.mod_eq_of_lt hp.1] at this
      have hlt : (x * x - 1) % p < p := Nat.mod_lt _ hp.pos
      by_cases hs : (x * x - 1) % p + 1 < p
      · rw [Nat.mod_eq_of_lt hs] at this; omega
      · have heq : (x * x - 1) % p + 1 = p := by omega
        rw [heq, Nat.mod_self] at this; omega
    exact Nat.dvd_of_mod_eq_zero hmod0
  rcases hp.dvd_mul hdvd with h1 | h2
  · left
    by_cases hx1 : x = 1
    · exact hx1
    · exfalso; have := Nat.le_of_dvd (by omega) h1; omega
  · right
    have := Nat.le_of_dvd (by omega) h2
    omega

theorem legendre_mod {p : Nat} (_hp : 0 < p) (a b : Int) (h : a % (p : Int) = b % (p : Int)) :
    legendre a p = legendre b p := by
  unfold legendre modNat
  rw [h]

theorem legendre_of_dvd {p : Nat} (_hp : 0 < p) {a : Int} (h : (p : Int) ∣ a) :
    legendre a p = 0 := by
  unfold legendre modNat
  have : a % (p : Int) = 0 := Int.emod_eq_zero_of_dvd h
  rw [this]; rfl

theorem legendre_one {p : Nat} (hp : IsPrime p) : legendre 1 p = 1 := by
  unfold legendre
  have h1 : modNat 1 p = 1 := by
    change modNat (1 : Nat) p = 1
    rw [modNat_ofNat 1 p, Nat.mod_eq_of_lt hp.1]
  rw [h1]
  simp [Nat.one_pow, Nat.mod_eq_of_lt hp.1]

theorem legendre_neg_one {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    legendre (-1) p = if p % 4 = 1 then 1 else -1 := by
  unfold legendre
  have hm : modNat (-1) p = p - 1 := by
    unfold modNat
    have hp2 : 2 ≤ p := hp.1
    have : (-1 : Int) % (p : Int) = (p - 1 : Nat) := by
      have h1 : (-1 : Int) = (p - 1 : Nat) + (p : Int) * (-1) := by omega
      rw [h1, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [this, Int.toNat_natCast]
  rw [hm]
  have hne : p - 1 ≠ 0 := by have := hp.1; omega
  rw [if_neg hne]
  -- (p - 1) ^ k % p = if k % 2 = 0 then 1 else p - 1
  have hpow : ∀ k, (p - 1) ^ k % p = if k % 2 = 0 then 1 else p - 1 := by
    intro k
    induction k with
    | zero => simp [Nat.mod_eq_of_lt hp.1]
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
      split
      · rename_i hev
        have hodd' : ¬ (k + 1) % 2 = 0 := by omega
        rw [if_neg hodd', Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by have := hp.1; omega)]
      · rename_i hodd'
        have hev : (k + 1) % 2 = 0 := by omega
        rw [if_pos hev]
        have hpm : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by have := hp.1; omega)
        rw [hpm]; exact pred_sq_mod hp.1
  rw [hpow ((p - 1) / 2)]
  by_cases h4 : p % 4 = 1
  · have : ((p - 1) / 2) % 2 = 0 := by omega
    rw [if_pos this, if_pos h4, if_pos rfl]
  · have : ((p - 1) / 2) % 2 ≠ 0 := by omega
    have hne1 : p - 1 ≠ 1 := by have := hp.1; omega
    rw [if_neg this, if_neg hne1, if_neg h4]

theorem legendre_mul {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (a b : Int) :
    legendre (a * b) p = legendre a p * legendre b p := by
  unfold legendre
  rw [modNat_mul a b hp.pos]
  let ra := modNat a p
  let rb := modNat b p
  have hralt : ra < p := modNat_lt hp.pos a
  have hrblt : rb < p := modNat_lt hp.pos b
  by_cases ha0 : ra = 0
  · change (if (ra * rb) % p = 0 then 0 else _) = (if ra = 0 then 0 else _) * _
    simp [ha0]
  · by_cases hb0 : rb = 0
    · change (if (ra * rb) % p = 0 then 0 else _) = _ * (if rb = 0 then 0 else _)
      simp [hb0]
    · have hab0 : (ra * rb) % p ≠ 0 := by
        intro h0
        rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
        · have := Nat.le_of_dvd (by omega) h1; omega
        · have := Nat.le_of_dvd (by omega) h2; omega
      rw [if_neg hab0, if_neg ha0, if_neg hb0]
      have ha_mod : ra % p ≠ 0 := by rw [Nat.mod_eq_of_lt hralt]; exact ha0
      have hb_mod : rb % p ≠ 0 := by rw [Nat.mod_eq_of_lt hrblt]; exact hb0
      have hpow : ((ra * rb) % p) ^ ((p - 1) / 2) % p =
                  ((ra ^ ((p - 1) / 2) % p) * (rb ^ ((p - 1) / 2) % p)) % p := by
        rw [pow_mod_eq, Nat.mul_pow, Nat.mul_mod]
      rw [hpow]
      have hne1 : p - 1 ≠ 1 := by have := hp.1; omega
      have hsq : ((p - 1) * (p - 1)) % p = 1 := pred_sq_mod hp.1
      rcases euler_dichotomy hp hodd ha_mod with ha1 | ha2 <;>
      rcases euler_dichotomy hp hodd hb_mod with hb1 | hb2
      · rw [ha1, hb1, Nat.one_mul, Nat.mod_eq_of_lt hp.1]; simp
      · rw [ha1, hb2, Nat.one_mul, Nat.mod_eq_of_lt (by have := hp.1; omega)]
        simp [hne1]
      · rw [ha2, hb1, Nat.mul_one, Nat.mod_eq_of_lt (by have := hp.1; omega)]
        simp [hne1]
      · rw [ha2, hb2, hsq]; simp [hne1]

theorem legendre_sq_ne_neg_one {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    {a x : Int} (h : (x * x) % (p : Int) = a % (p : Int)) :
    legendre a p ≠ -1 := by
  rw [← legendre_mod hp.pos (x * x) a h, legendre_mul hp hodd x x]
  have hval : legendre x p = 0 ∨ legendre x p = 1 ∨ legendre x p = -1 := by
    unfold legendre; dsimp only
    split
    · left; rfl
    · split
      · right; left; rfl
      · right; right; rfl
  rcases hval with h1 | h1 | h1 <;> simp [h1]

/-! ## Section 4: Gauss's Lemma and Second Supplement `(2 / p)` -/

/-- Product of `f 1 * f 2 * ... * f m` modulo `p`. -/
def prodMod (m p : Nat) (f : Nat → Nat) : Nat :=
  match m with
  | 0 => 1 % p
  | m' + 1 => (prodMod m' p f * f (m' + 1)) % p

theorem prodMod_lt {m p : Nat} (hp : 0 < p) (f : Nat → Nat) : prodMod m p f < p := by
  cases m with
  | zero => exact Nat.mod_lt 1 hp
  | succ m' => exact Nat.mod_lt _ hp

theorem prodMod_mul (m p : Nat) (f g : Nat → Nat) :
    prodMod m p (fun k => f k * g k) = (prodMod m p f * prodMod m p g) % p := by
  induction m with
  | zero => simp [prodMod]
  | succ m ih =>
    simp only [prodMod, ih]
    conv => lhs; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    conv => rhs; rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
    have : prodMod m p f * prodMod m p g * (f (m + 1) * g (m + 1)) =
           prodMod m p f * f (m + 1) * (prodMod m p g * g (m + 1)) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (prodMod m p g),
          Nat.mul_comm (prodMod m p g) (f (m + 1)), Nat.mul_assoc]
    rw [this]

theorem prodMod_const (m p c : Nat) :
    prodMod m p (fun _ => c) = c ^ m % p := by
  induction m with
  | zero => simp [prodMod]
  | succ m ih =>
    simp only [prodMod, ih, Nat.pow_succ]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem prodMod_congr (m p : Nat) (f g : Nat → Nat) (h : ∀ k, 1 ≤ k → k ≤ m → f k % p = g k % p) :
    prodMod m p f = prodMod m p g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prodMod]
    rw [ih (fun k hk1 hk2 => h k hk1 (Nat.le_succ_of_le hk2))]
    rw [Nat.mul_mod, h (m + 1) (by omega) (Nat.le_refl _), ← Nat.mul_mod]

/-- Count of `k ∈ {1, ..., m}` satisfying `P k`. -/
def countRange (m : Nat) (P : Nat → Bool) : Nat :=
  match m with
  | 0 => 0
  | m' + 1 => countRange m' P + if P (m' + 1) then 1 else 0

theorem prodMod_neg_flip {p : Nat} (hp : IsPrime p) (m : Nat) (f : Nat → Nat)
    (P : Nat → Bool) (hlt : ∀ k, 1 ≤ k → k ≤ m → f k < p) :
    prodMod m p (fun k => if P k then p - f k else f k) =
    (((p - 1) ^ countRange m P) * prodMod m p f) % p := by
  induction m with
  | zero =>
    simp only [prodMod, countRange, Nat.pow_zero, Nat.one_mul, Nat.mod_mod]
  | succ m ih =>
    simp only [prodMod, countRange]
    rw [ih (fun k hk1 hk2 => hlt k hk1 (Nat.le_succ_of_le hk2))]
    have hfk : f (m + 1) < p := hlt (m + 1) (by omega) (Nat.le_refl _)
    cases hP : P (m + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      conv => rhs; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.mul_assoc]
    · simp only [↓reduceIte, Nat.pow_succ]
      have hsub : (p - f (m + 1)) % p = ((p - 1) * f (m + 1)) % p := by
        have h1 : (p - 1) * f (m + 1) + f (m + 1) = p * f (m + 1) := by
          rw [Nat.mul_sub_right_distrib, Nat.one_mul]
          have : f (m + 1) ≤ p * f (m + 1) := Nat.le_mul_of_pos_left _ hp.pos
          omega
        have h2 : (p - f (m + 1)) + f (m + 1) = p := by omega
        have h3 : ((p - 1) * f (m + 1) + f (m + 1)) % p = 0 := by rw [h1, Nat.mul_mod_right]
        have h4 : (p - f (m + 1) + f (m + 1)) % p = 0 := by rw [h2, Nat.mod_self]
        rw [Nat.add_mod] at h3 h4
        have hlt1 : ((p - 1) * f (m + 1)) % p < p := Nat.mod_lt _ hp.pos
        have hlt2 : (p - f (m + 1)) % p < p := Nat.mod_lt _ hp.pos
        have hlt3 : f (m + 1) % p < p := Nat.mod_lt _ hp.pos
        by_cases hc1 : ((p - 1) * f (m + 1)) % p + f (m + 1) % p < p <;>
        by_cases hc2 : (p - f (m + 1)) % p + f (m + 1) % p < p
        · rw [Nat.mod_eq_of_lt hc1] at h3; rw [Nat.mod_eq_of_lt hc2] at h4; omega
        · rw [Nat.mod_eq_of_lt hc1] at h3
          have heq : (p - f (m + 1)) % p + f (m + 1) % p - p < p := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt heq] at h4; omega
        · rw [Nat.mod_eq_of_lt hc2] at h4
          have heq : ((p - 1) * f (m + 1)) % p + f (m + 1) % p - p < p := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt heq] at h3; omega
        · have heq1 : ((p - 1) * f (m + 1)) % p + f (m + 1) % p - p < p := by omega
          have heq2 : (p - f (m + 1)) % p + f (m + 1) % p - p < p := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt heq1] at h3
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt heq2] at h4
          omega
      rw [Nat.mul_mod, Nat.mod_mod, hsub, ← Nat.mul_mod]
      conv => rhs; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hre : (p - 1) ^ countRange m P * prodMod m p f * ((p - 1) * f (m + 1)) =
                 (p - 1) ^ countRange m P * (p - 1) * (prodMod m p f * f (m + 1)) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (prodMod m p f),
            Nat.mul_comm (prodMod m p f) (p - 1), Nat.mul_assoc]
      rw [hre]

/-- Bijection invariance for finite products and sums on `{1, ..., m}` via `List.range'`. -/
def listProdMod (p : Nat) : List Nat → Nat
  | [] => 1 % p
  | x :: xs => (listProdMod p xs * x) % p

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => listSum xs + x

-- listProdMod_append and listSum_append not needed

theorem listProdMod_erase {p : Nat} (_hp : 0 < p) {l : List Nat} {x : Nat} (hx : x ∈ l) :
    listProdMod p l = (listProdMod p (l.erase x) * x) % p := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy
      simp [List.erase, listProdMod]
    · have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hxy
        · exact hmem
      have her : (y :: ys).erase x = y :: ys.erase x := by
        simp [List.erase, BEq.beq, hxy]
      rw [her]
      simp only [listProdMod]
      rw [ih hx']
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      conv => rhs; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have : listProdMod p (ys.erase x) * x * y = listProdMod p (ys.erase x) * y * x := by
        rw [Nat.mul_assoc, Nat.mul_comm x y, ← Nat.mul_assoc]
      rw [this]

theorem listSum_erase {l : List Nat} {x : Nat} (hx : x ∈ l) :
    listSum l = listSum (l.erase x) + x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy; simp [List.erase, listSum]
    · have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hxy
        · exact hmem
      have her : (y :: ys).erase x = y :: ys.erase x := by
        simp [List.erase, BEq.beq, hxy]
      rw [her]; simp only [listSum, ih hx']; omega

/-- If two lists have the same length, no duplicates, and every element of `l1` is in `l2`,
    then they have the same `listProdMod` and `listSum`. -/
theorem nodup_subset_prod_sum {p : Nat} (hp : 0 < p) :
    ∀ (l1 l2 : List Nat), l1.Nodup → l2.Nodup → l1.length = l2.length →
    (∀ x, x ∈ l1 → x ∈ l2) →
    listProdMod p l1 = listProdMod p l2 ∧ listSum l1 = listSum l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ hlen _
    cases l2 with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro l2 hnd1 hnd2 hlen hsub
    have ha_in : a ∈ l2 := hsub a (List.mem_cons_self)
    have hnd_as : as.Nodup := (List.nodup_cons.mp hnd1).2
    have ha_notin : a ∉ as := (List.nodup_cons.mp hnd1).1
    have hnd_er : (l2.erase a).Nodup := hnd2.erase a
    have hlen_er : as.length = (l2.erase a).length := by
      have := List.length_erase_of_mem ha_in
      simp at hlen
      omega
    have hsub_er : ∀ x, x ∈ as → x ∈ l2.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => ha_notin (h ▸ hx)
      have hxl2 : x ∈ l2 := hsub x (List.mem_cons_of_mem a hx)
      exact (List.mem_erase_of_ne hxa).mpr hxl2
    obtain ⟨hprod, hsum⟩ := ih (l2.erase a) hnd_as hnd_er hlen_er hsub_er
    constructor
    · rw [listProdMod_erase hp ha_in, ← hprod]; rfl
    · rw [listSum_erase ha_in, ← hsum]; rfl

def mapRange (m : Nat) (f : Nat → Nat) : List Nat :=
  match m with
  | 0 => []
  | m' + 1 => f (m' + 1) :: mapRange m' f

theorem mapRange_length (m : Nat) (f : Nat → Nat) : (mapRange m f).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [mapRange, ih]

theorem mem_mapRange {m : Nat} {f : Nat → Nat} {y : Nat} :
    y ∈ mapRange m f ↔ ∃ k, 1 ≤ k ∧ k ≤ m ∧ f k = y := by
  induction m with
  | zero =>
    simp only [mapRange, List.not_mem_nil, false_iff]
    rintro ⟨k, hk1, hk2, _⟩; omega
  | succ m ih =>
    simp only [mapRange, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨k, hk1, hk2, hfk⟩)
      · exact ⟨m + 1, by omega, by omega, rfl⟩
      · exact ⟨k, hk1, by omega, hfk⟩
    · rintro ⟨k, hk1, hk2, hfk⟩
      by_cases hkm : k = m + 1
      · left; rw [← hkm, hfk]
      · right; exact ⟨k, hk1, by omega, hfk⟩

theorem mapRange_nodup {m : Nat} {f : Nat → Nat}
    (hinj : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → f i = f j → i = j) :
    (mapRange m f).Nodup := by
  induction m with
  | zero => simp [mapRange]
  | succ m ih =>
    simp only [mapRange, List.nodup_cons]
    refine ⟨?_, ih (fun i j hi1 hi2 hj1 hj2 => hinj i j hi1 (by omega) hj1 (by omega))⟩
    intro hmem
    obtain ⟨k, hk1, hk2, hfk⟩ := mem_mapRange.mp hmem
    have := hinj k (m + 1) hk1 (by omega) (by omega) (by omega) hfk
    omega

theorem listProdMod_mapRange (m p : Nat) (f : Nat → Nat) :
    listProdMod p (mapRange m f) = prodMod m p f := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [mapRange, listProdMod, prodMod, ih]

theorem listSum_mapRange (m : Nat) (f : Nat → Nat) :
    listSum (mapRange m f) = natSum m (fun i => f (i + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [mapRange, listSum, natSum, ih]

/-- Gauss's count `μ(r, p)` = number of `k ∈ {1, ..., (p-1)/2}` with `(r*k) % p > (p-1)/2`. -/
def gaussMu (r p : Nat) : Nat :=
  countRange ((p - 1) / 2) (fun k => decide ((r * k) % p > (p - 1) / 2))

theorem gauss_bijection {p r : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hr : r % p ≠ 0) :
    let m := (p - 1) / 2
    let g := fun k => if (r * k) % p > m then p - (r * k) % p else (r * k) % p
    prodMod m p g = prodMod m p id ∧
    natSum m (fun i => g (i + 1)) = natSum m (fun i => i + 1) := by
  intro m g
  have hm2 : 2 * m + 1 = p := by have := hp.1; omega
  have hinj : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → g i = g j → i = j := by
    intro i j hi1 hi2 hj1 hj2 hij
    have hri_lt : (r * i) % p < p := Nat.mod_lt _ hp.pos
    have hrj_lt : (r * j) % p < p := Nat.mod_lt _ hp.pos
    have hri_pos : 0 < (r * i) % p := by
      rcases Nat.eq_zero_or_pos ((r * i) % p) with h0' | hpos
      · exfalso
        rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero h0') with h1 | h2
        · exact hr (Nat.mod_eq_zero_of_dvd h1)
        · have := Nat.le_of_dvd (by omega) h2; omega
      · exact hpos
    have hrj_pos : 0 < (r * j) % p := by
      rcases Nat.eq_zero_or_pos ((r * j) % p) with h0' | hpos
      · exfalso
        rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero h0') with h1 | h2
        · exact hr (Nat.mod_eq_zero_of_dvd h1)
        · have := Nat.le_of_dvd (by omega) h2; omega
      · exact hpos
    -- Either (r*i)%p = (r*j)%p or (r*i)%p + (r*j)%p = p
    have hcases : (r * i) % p = (r * j) % p ∨ (r * i) % p + (r * j) % p = p := by
      simp only [g] at hij
      split at hij <;> split at hij <;> omega
    rcases hcases with heq | hsum
    · -- p ∣ r * |i - j|
      by_cases hle : i ≤ j
      · have hdvd : p ∣ r * (j - i) := by
          have h1 : r * (j - i) + r * i = r * j := by
            rw [Nat.mul_sub_left_distrib]
            have : r * i ≤ r * j := Nat.mul_le_mul_left r hle
            omega
          have hmod0 : (r * (j - i)) % p = 0 := by
            have : (r * (j - i) + r * i) % p = (r * i) % p := by rw [h1, heq]
            rw [Nat.add_mod] at this
            have hlt1 : (r * (j - i)) % p < p := Nat.mod_lt _ hp.pos
            by_cases hs : (r * (j - i)) % p + (r * i) % p < p
            · rw [Nat.mod_eq_of_lt hs] at this; omega
            · have hlt2 : (r * (j - i)) % p + (r * i) % p - p < p := by omega
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at this; omega
          exact Nat.dvd_of_mod_eq_zero hmod0
        rcases hp.dvd_mul hdvd with h1 | h2
        · exact absurd (Nat.mod_eq_zero_of_dvd h1) hr
        · by_cases hji : j = i
          · exact hji.symm
          · exfalso; have := Nat.le_of_dvd (by omega) h2; omega
      · have hdvd : p ∣ r * (i - j) := by
          have h1 : r * (i - j) + r * j = r * i := by
            rw [Nat.mul_sub_left_distrib]
            have : r * j ≤ r * i := Nat.mul_le_mul_left r (by omega)
            omega
          have hmod0 : (r * (i - j)) % p = 0 := by
            have : (r * (i - j) + r * j) % p = (r * j) % p := by rw [h1, heq]
            rw [Nat.add_mod] at this
            have hlt1 : (r * (i - j)) % p < p := Nat.mod_lt _ hp.pos
            by_cases hs : (r * (i - j)) % p + (r * j) % p < p
            · rw [Nat.mod_eq_of_lt hs] at this; omega
            · have hlt2 : (r * (i - j)) % p + (r * j) % p - p < p := by omega
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at this; omega
          exact Nat.dvd_of_mod_eq_zero hmod0
        rcases hp.dvd_mul hdvd with h1 | h2
        · exact absurd (Nat.mod_eq_zero_of_dvd h1) hr
        · exfalso; have := Nat.le_of_dvd (by omega) h2; omega
    · -- p ∣ r * (i + j), impossible since 1 ≤ i + j ≤ 2m < p
      exfalso
      have hdvd : p ∣ r * (i + j) := by
        rw [Nat.mul_add]
        have : (r * i + r * j) % p = 0 := by
          rw [Nat.add_mod, hsum, Nat.mod_self]
        exact Nat.dvd_of_mod_eq_zero this
      rcases hp.dvd_mul hdvd with h1 | h2
      · exact hr (Nat.mod_eq_zero_of_dvd h1)
      · have := Nat.le_of_dvd (by omega) h2; omega
  have hsub : ∀ x, x ∈ mapRange m g → x ∈ mapRange m id := by
    intro x hx
    obtain ⟨k, hk1, hk2, hgk⟩ := mem_mapRange.mp hx
    rw [mem_mapRange]
    refine ⟨x, ?_, ?_, rfl⟩
    · have hrk_lt : (r * k) % p < p := Nat.mod_lt _ hp.pos
      have hrk_pos : 0 < (r * k) % p := by
        rcases Nat.eq_zero_or_pos ((r * k) % p) with h0' | hpos
        · exfalso
          rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero h0') with h1 | h2
          · exact hr (Nat.mod_eq_zero_of_dvd h1)
          · have := Nat.le_of_dvd (by omega) h2; omega
        · exact hpos
      rw [← hgk]; simp only [g]; split <;> omega
    · rw [← hgk]; simp only [g]; split <;> omega
  have hres := nodup_subset_prod_sum hp.pos (mapRange m g) (mapRange m id)
    (mapRange_nodup hinj)
    (mapRange_nodup (fun _ _ _ _ _ _ h => h))
    (by rw [mapRange_length, mapRange_length])
    hsub
  rw [listProdMod_mapRange, listProdMod_mapRange, listSum_mapRange, listSum_mapRange] at hres
  exact hres

theorem prodMod_id_coprime {p : Nat} (hp : IsPrime p) (m : Nat) (hm : m < p) :
    prodMod m p id % p ≠ 0 := by
  induction m with
  | zero =>
    simp [prodMod, Nat.mod_eq_of_lt hp.1]
  | succ m ih =>
    simp only [prodMod, id, Nat.mod_mod]
    intro h0
    rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
    · exact ih (by omega) (Nat.mod_eq_zero_of_dvd h1)
    · have := Nat.le_of_dvd (by omega) h2; omega

theorem gauss_lemma {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (a : Int)
    (ha : modNat a p ≠ 0) :
    legendre a p = if gaussMu (modNat a p) p % 2 = 0 then 1 else -1 := by
  let r := modNat a p
  let m := (p - 1) / 2
  have hrlt : r < p := modNat_lt hp.pos a
  have hrmod : r % p ≠ 0 := by rw [Nat.mod_eq_of_lt hrlt]; exact ha
  have hbij := (gauss_bijection hp hodd hrmod).1
  have hflip := prodMod_neg_flip hp m (fun k => (r * k) % p)
    (fun k => decide ((r * k) % p > m)) (fun k _ _ => Nat.mod_lt _ hp.pos)
  have heq_f : prodMod m p (fun k => if decide ((r * k) % p > m) then p - (r * k) % p else (r * k) % p) =
               prodMod m p (fun k => if (r * k) % p > m then p - (r * k) % p else (r * k) % p) := by
    apply prodMod_congr; intro k _ _; by_cases h : (r * k) % p > m <;> simp [h]
  rw [heq_f, hbij] at hflip
  have hprod_rk : prodMod m p (fun k => (r * k) % p) = (r ^ m * prodMod m p id) % p := by
    have h1 : prodMod m p (fun k => (r * k) % p) = prodMod m p (fun k => r * k) := by
      apply prodMod_congr; intro k _ _; exact Nat.mod_mod _ _
    rw [h1, prodMod_mul, prodMod_const]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rfl
  rw [hprod_rk] at hflip
  have hcancel : prodMod m p id = ((p - 1) ^ gaussMu r p * r ^ m * prodMod m p id) % p := by
    unfold gaussMu
    calc prodMod m p id
        = ((p - 1) ^ countRange m (fun k => decide ((r * k) % p > m)) *
           ((r ^ m * prodMod m p id) % p)) % p := hflip
      _ = ((p - 1) ^ countRange m (fun k => decide ((r * k) % p > m)) *
           (r ^ m * prodMod m p id)) % p := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((p - 1) ^ countRange m (fun k => decide ((r * k) % p > m)) * r ^ m *
           prodMod m p id) % p := by rw [Nat.mul_assoc]
  -- Cancel prodMod m p id (coprime to p)
  let P := prodMod m p id
  let C := ((p - 1) ^ gaussMu r p * r ^ m) % p
  have hPne : P % p ≠ 0 := prodMod_id_coprime hp m (by have := hp.1; omega)
  have hPC : (C * P) % p = P % p := by
    have hPlt : P < p := prodMod_lt hp.pos id
    rw [Nat.mod_eq_of_lt hPlt]
    calc (C * P) % p
        = (((p - 1) ^ gaussMu r p * r ^ m) * P) % p := by
          simp only [C, Nat.mul_mod, Nat.mod_mod]
      _ = P := hcancel.symm
  have hC1 : C = 1 := by
    have hClt : C < p := Nat.mod_lt _ hp.pos
    have hCpos : 1 ≤ C := by
      rcases Nat.eq_zero_or_pos C with h0 | hpos
      · rw [h0, Nat.zero_mul, Nat.zero_mod] at hPC; exact absurd hPC.symm hPne
      · exact hpos
    have hdvd : p ∣ (C - 1) * P := by
      have h1 : (C - 1) * P + P = C * P := by
        rw [Nat.mul_sub_right_distrib, Nat.one_mul]
        have : P ≤ C * P := Nat.le_mul_of_pos_left P hCpos
        omega
      have hmod0 : ((C - 1) * P) % p = 0 := by
        have : ((C - 1) * P + P) % p = P % p := by rw [h1]; exact hPC
        rw [Nat.add_mod] at this
        have hlt1 : ((C - 1) * P) % p < p := Nat.mod_lt _ hp.pos
        have hlt2 : P % p < p := Nat.mod_lt _ hp.pos
        by_cases hs : ((C - 1) * P) % p + P % p < p
        · rw [Nat.mod_eq_of_lt hs] at this; omega
        · have hlt3 : ((C - 1) * P) % p + P % p - p < p := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt3] at this; omega
      exact Nat.dvd_of_mod_eq_zero hmod0
    rcases hp.dvd_mul hdvd with h1 | h2
    · by_cases hCeq : C = 1
      · exact hCeq
      · exfalso; have := Nat.le_of_dvd (by omega) h1; omega
    · exact absurd (Nat.mod_eq_zero_of_dvd h2) hPne
  -- Now (p-1)^mu * r^m ≡ 1 (mod p)
  have hpow_neg1 : (p - 1) ^ gaussMu r p % p = if gaussMu r p % 2 = 0 then 1 else p - 1 := by
    clear hC1 hPC hcancel hflip hbij hprod_rk heq_f
    induction (gaussMu r p) with
    | zero => simp [Nat.mod_eq_of_lt hp.1]
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
      split
      · rename_i hev
        have hodd' : ¬ (k + 1) % 2 = 0 := by omega
        rw [if_neg hodd', Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by have := hp.1; omega)]
      · rename_i hodd'
        have hev : (k + 1) % 2 = 0 := by omega
        rw [if_pos hev]
        have hpm : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by have := hp.1; omega)
        rw [hpm]; exact pred_sq_mod hp.1
  have hC1' : (((p - 1) ^ gaussMu r p % p) * (r ^ m % p)) % p = 1 := by
    rw [← Nat.mul_mod]; exact hC1
  rw [hpow_neg1] at hC1'
  unfold legendre
  simp only [r, ha, ↓reduceIte]
  have hne1 : p - 1 ≠ 1 := by have := hp.1; omega
  rcases euler_dichotomy hp hodd hrmod with hrm1 | hrm2
  · rw [hrm1, if_pos rfl]
    by_cases hmu : gaussMu r p % 2 = 0
    · rw [if_pos hmu]
    · exfalso
      rw [if_neg hmu, hrm1, Nat.mul_one, Nat.mod_eq_of_lt (by have := hp.1; omega)] at hC1'
      exact hne1 hC1'
  · rw [hrm2, if_neg hne1]
    by_cases hmu : gaussMu r p % 2 = 0
    · exfalso
      rw [if_pos hmu, hrm2, Nat.one_mul, Nat.mod_eq_of_lt (by have := hp.1; omega)] at hC1'
      exact hne1 hC1'
    · rw [if_neg hmu]

/-- Second Supplement: `(2 / p) = 1` iff `p ≡ 1 or 7 (mod 8)`. -/
theorem legendre_two {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    legendre 2 p = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hmod2 : modNat 2 p = 2 := by
    change modNat (2 : Nat) p = 2
    rw [modNat_ofNat 2 p, Nat.mod_eq_of_lt (by omega)]
  have hne0 : modNat 2 p ≠ 0 := by rw [hmod2]; omega
  rw [gauss_lemma hp hodd 2 hne0, hmod2]
  -- Count k ∈ {1, ..., (p-1)/2} with (2*k) % p > (p-1)/2.
  -- Since 2*k ≤ p - 1 < p, (2*k) % p = 2*k, so condition is 2*k > (p-1)/2.
  have hcount : ∀ m, m ≤ (p - 1) / 2 →
      countRange m (fun k => decide ((2 * k) % p > (p - 1) / 2)) = m - (p - 1) / 4 := by
    intro m hm
    induction m with
    | zero => simp [countRange]
    | succ m ih =>
      simp only [countRange, ih (by omega)]
      have hlt : 2 * (m + 1) < p := by omega
      have hmod_eq : (2 * (m + 1)) % p = 2 * (m + 1) := Nat.mod_eq_of_lt hlt
      by_cases h : 2 * (m + 1) > (p - 1) / 2
      · have h' : (2 * (m + 1)) % p > (p - 1) / 2 := by omega
        rw [if_pos (decide_eq_true h')]; omega
      · have h' : ¬ (2 * (m + 1)) % p > (p - 1) / 2 := by omega
        rw [if_neg (by simp [h'])]; omega
  unfold gaussMu
  rw [hcount ((p - 1) / 2) (Nat.le_refl _)]
  have hpar : ((p - 1) / 2 - (p - 1) / 4) % 2 = 0 ↔ (p % 8 = 1 ∨ p % 8 = 7) := by omega
  by_cases h8 : p % 8 = 1 ∨ p % 8 = 7
  · rw [if_pos (hpar.mpr h8), if_pos h8]
  · rw [if_neg (fun hc => h8 (hpar.mp hc)), if_neg h8]

/-! ## Section 5: Eisenstein's Lemma and Quadratic Reciprocity for Odd Primes -/

theorem eisenstein_lemma {p a : Nat} (hp : IsPrime p) (hodd_p : p % 2 = 1)
    (hodd_a : a % 2 = 1) (ha : a % p ≠ 0) :
    gaussMu (a % p) p % 2 = natSum ((p - 1) / 2) (fun i => (a * (i + 1)) / p) % 2 := by
  let m := (p - 1) / 2
  let r := a % p
  have hsum_bij := (gauss_bijection hp hodd_p (by rw [Nat.mod_mod]; exact ha)).2
  -- First, note ((r * k) % p) = ((a * k) % p)
  have hmod_eq : ∀ k, (r * k) % p = (a * k) % p := fun k => by
    simp only [r, Nat.mul_mod, Nat.mod_mod]
  -- Compare natSum m (fun i => g (i+1)) and natSum m (fun i => (a*(i+1)) % p) mod 2:
  -- For each k, g k + (a*k)%p is either 2*((a*k)%p) (even) or p (odd, when (a*k)%p > m).
  have hparity_g : ∀ n,
      (natSum n (fun i =>
        if (r * (i + 1)) % p > m then p - (r * (i + 1)) % p else (r * (i + 1)) % p) +
       natSum n (fun i => (a * (i + 1)) % p)) % 2 =
      countRange n (fun k => decide ((r * k) % p > m)) % 2 := by
    intro n
    induction n with
    | zero => simp [natSum, countRange]
    | succ n ih =>
      simp only [natSum, countRange]
      have hrk_lt : (r * (n + 1)) % p < p := Nat.mod_lt _ hp.pos
      rw [← hmod_eq (n + 1)]
      by_cases hgt : (r * (n + 1)) % p > m
      · rw [if_pos hgt, if_pos (decide_eq_true hgt)]
        have : (p - (r * (n + 1)) % p) + (r * (n + 1)) % p = p := by omega
        omega
      · rw [if_neg hgt, if_neg (by simp [hgt])]
        omega
  have h1 := hparity_g m
  rw [hsum_bij] at h1
  -- Second, a * k = p * (a * k / p) + (a * k) % p, sum over k = 1..m
  have hdivmod : ∀ n,
      a * natSum n (fun i => i + 1) =
      p * natSum n (fun i => (a * (i + 1)) / p) + natSum n (fun i => (a * (i + 1)) % p) := by
    intro n
    induction n with
    | zero => simp [natSum]
    | succ n ih =>
      change a * (natSum n (fun i => i + 1) + (n + 1)) =
             p * (natSum n (fun i => (a * (i + 1)) / p) + (a * (n + 1)) / p) +
             (natSum n (fun i => (a * (i + 1)) % p) + (a * (n + 1)) % p)
      rw [Nat.mul_add a (natSum n _) (n + 1), ih, Nat.mul_add p]
      have hdm := Nat.div_add_mod (a * (n + 1)) p
      omega
  have h2 := hdivmod m
  -- Take h2 mod 2: since a % 2 = 1 and p % 2 = 1:
  have h2_mod : natSum m (fun i => i + 1) % 2 =
      (natSum m (fun i => (a * (i + 1)) / p) + natSum m (fun i => (a * (i + 1)) % p)) % 2 := by
    have hL : (a * natSum m (fun i => i + 1)) % 2 = natSum m (fun i => i + 1) % 2 := by
      rw [Nat.mul_mod, hodd_a, Nat.one_mul, Nat.mod_mod]
    have hR : (p * natSum m (fun i => (a * (i + 1)) / p) +
               natSum m (fun i => (a * (i + 1)) % p)) % 2 =
              (natSum m (fun i => (a * (i + 1)) / p) +
               natSum m (fun i => (a * (i + 1)) % p)) % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, hodd_p, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod]
    rw [← hL, h2, hR]
  unfold gaussMu
  have h1' : (natSum m (fun i => i + 1) + natSum m (fun i => (a * (i + 1)) % p)) % 2 =
             countRange m (fun k => decide ((r * k) % p > m)) % 2 := h1
  change countRange m (fun k => decide ((r * k) % p > m)) % 2 =
         natSum m (fun i => (a * (i + 1)) / p) % 2
  omega

/-- Lattice-point counting identity for distinct odd primes `p, q`:
    `∑_{x=1}^{(p-1)/2} ⌊qx/p⌋ + ∑_{y=1}^{(q-1)/2} ⌊py/q⌋ = ((p-1)/2) * ((q-1)/2)`. -/
theorem lattice_count {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q)
    (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) :
    natSum ((p - 1) / 2) (fun i => (q * (i + 1)) / p) +
    natSum ((q - 1) / 2) (fun j => (p * (j + 1)) / q) =
    ((p - 1) / 2) * ((q - 1) / 2) := by
  let M := (p - 1) / 2
  let N := (q - 1) / 2
  -- For any a ≤ M and b ≤ N, count pairs (x, y) ∈ [1..a] × [1..b] with q*x > p*y vs p*y > q*x.
  have hneq : ∀ x y, 1 ≤ x → x ≤ M → 1 ≤ y → y ≤ N → q * x ≠ p * y := by
    intro x y hx1 hx2 hy1 hy2 heq
    have hdvd : p ∣ q * x := ⟨y, heq⟩
    rcases hp.dvd_mul hdvd with h1 | h2
    · rcases hq.2 p h1 with h1' | h2'
      · exact hp.ne_one h1'
      · exact hne h2'
    · have := Nat.le_of_dvd (by omega) h2; omega
  -- Count pairs (x, y) in [1..a] × [1..b] with q*x > p*y
  let c1 (a b : Nat) : Nat := natSum a (fun i => countRange b (fun j => decide (q * (i + 1) > p * j)))
  let c2 (a b : Nat) : Nat := natSum b (fun j => countRange a (fun i => decide (p * (j + 1) > q * i)))
  have hsum : ∀ a b, a ≤ M → b ≤ N → c1 a b + c2 a b = a * b := by
    intro a
    induction a with
    | zero =>
      intro b _ _
      simp only [c1, c2, natSum, countRange, Nat.zero_mul, Nat.zero_add]
      clear hneq
      suffices ∀ k, natSum k (fun _ => 0) = 0 from this b
      intro k; induction k with | zero => rfl | succ k ihk => simp [natSum, ihk]
    | succ a iha =>
      intro b ha hb
      have hc1_step : c1 (a + 1) b = c1 a b + countRange b (fun j => decide (q * (a + 1) > p * j)) := rfl
      have hc2_step : c2 (a + 1) b = c2 a b + countRange b (fun j => decide (p * j > q * (a + 1))) := by
        simp only [c2]
        clear iha hc1_step
        suffices ∀ k, natSum k (fun j => countRange (a + 1) (fun i => decide (p * (j + 1) > q * i))) =
                      natSum k (fun j => countRange a (fun i => decide (p * (j + 1) > q * i))) +
                      countRange k (fun j => decide (p * j > q * (a + 1))) from this b
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          change natSum k (fun j => countRange (a + 1) (fun i => decide (p * (j + 1) > q * i))) +
                 countRange (a + 1) (fun i => decide (p * (k + 1) > q * i)) = _
          rw [ihk]
          simp only [natSum, countRange]
          omega
      have hcomp : ∀ b', b' ≤ b →
          countRange b' (fun j => decide (q * (a + 1) > p * j)) +
          countRange b' (fun j => decide (p * j > q * (a + 1))) = b' := by
        intro b' hb'
        induction b' with
        | zero => rfl
        | succ b' ihb' =>
          simp only [countRange]
          have hne_ab := hneq (a + 1) (b' + 1) (by omega) (by omega) (by omega) (by omega)
          by_cases hgt : q * (a + 1) > p * (b' + 1)
          · have hlt : ¬ p * (b' + 1) > q * (a + 1) := by omega
            rw [if_pos (decide_eq_true hgt), if_neg (by simp [hlt])]
            have := ihb' (by omega); omega
          · have hlt : p * (b' + 1) > q * (a + 1) := by omega
            rw [if_neg (by simp [hgt]), if_pos (decide_eq_true hlt)]
            have := ihb' (by omega); omega
      rw [hc1_step, hc2_step]
      have h1 := iha b (by omega) hb
      have h2 := hcomp b (Nat.le_refl b)
      rw [Nat.add_mul, Nat.one_mul]
      omega
  -- Now relate countRange N (fun j => q*x > p*j) to (q*x) / p!
  have hcount_div : ∀ x, 1 ≤ x → x ≤ M →
      countRange N (fun j => decide (q * x > p * j)) = (q * x) / p := by
    intro x hx1 hx2
    have hdiv_le : (q * x) / p ≤ N := by
      have h1 : q * x ≤ q * M := Nat.mul_le_mul_left q hx2
      have h2 : 2 * (q * M) < p * (2 * N + 1) := by
        have hM : 2 * M + 1 = p := by have := hp.1; omega
        have hN : 2 * N + 1 = q := by have := hq.1; omega
        rw [hN]
        have : 2 * (q * M) = q * (2 * M) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc]
        rw [this, Nat.mul_comm p q]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have h3 : q * x < p * (N + 1) := by
        have hM : 2 * M + 1 = p := by have := hp.1; omega
        have hN : 2 * N + 1 = q := by have := hq.1; omega
        have : 2 * (q * x) ≤ 2 * (q * M) := Nat.mul_le_mul_left 2 h1
        have hmul2 : 2 * (p * (N + 1)) = p * (2 * N + 2) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 p, Nat.mul_assoc, Nat.mul_add]
        have hlt2 : p * (2 * N + 1) < p * (2 * N + 2) := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
        omega
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h3)
    have hgen : ∀ b, b ≤ N →
        countRange b (fun j => decide (q * x > p * j)) = min b ((q * x) / p) := by
      intro b hb
      induction b with
      | zero => simp [countRange]
      | succ b ihb =>
        simp only [countRange, ihb (by omega)]
        have hiff : q * x > p * (b + 1) ↔ b + 1 ≤ (q * x) / p := by
          have hne_xb := hneq x (b + 1) hx1 hx2 (by omega) hb
          constructor
          · intro hgt
            exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [Nat.mul_comm]; omega)
          · intro hle
            have := (Nat.le_div_iff_mul_le hp.pos).mp hle
            rw [Nat.mul_comm] at this
            omega
        by_cases h : q * x > p * (b + 1)
        · rw [if_pos (decide_eq_true h)]
          have hle := hiff.mp h
          omega
        · rw [if_neg (by simp [h])]
          have hgt : ¬ b + 1 ≤ (q * x) / p := fun hle => h (hiff.mpr hle)
          omega
    rw [hgen N (Nat.le_refl N)]
    omega
  have hcount_div2 : ∀ y, 1 ≤ y → y ≤ N →
      countRange M (fun i => decide (p * y > q * i)) = (p * y) / q := by
    intro y hy1 hy2
    have hdiv_le : (p * y) / q ≤ M := by
      have h1 : p * y ≤ p * N := Nat.mul_le_mul_left p hy2
      have h3 : p * y < q * (M + 1) := by
        have hM : 2 * M + 1 = p := by have := hp.1; omega
        have hN : 2 * N + 1 = q := by have := hq.1; omega
        have : 2 * (p * y) ≤ 2 * (p * N) := Nat.mul_le_mul_left 2 h1
        have hlt : 2 * (p * N) < q * (2 * M + 2) := by
          have : 2 * (p * N) = p * (2 * N) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 p, Nat.mul_assoc]
          rw [this]
          have : p * (2 * N) < p * q := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
          have : p * q < q * (2 * M + 2) := by
            rw [Nat.mul_comm p q]
            exact Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
          omega
        have hmul2 : 2 * (q * (M + 1)) = q * (2 * M + 2) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc, Nat.mul_add]
        omega
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h3)
    have hgen : ∀ a, a ≤ M →
        countRange a (fun i => decide (p * y > q * i)) = min a ((p * y) / q) := by
      intro a ha
      induction a with
      | zero => simp [countRange]
      | succ a iha =>
        simp only [countRange, iha (by omega)]
        have hiff : p * y > q * (a + 1) ↔ a + 1 ≤ (p * y) / q := by
          have hne_ay := hneq (a + 1) y (by omega) ha hy1 hy2
          constructor
          · intro hgt
            exact (Nat.le_div_iff_mul_le hq.pos).mpr (by rw [Nat.mul_comm]; omega)
          · intro hle
            have := (Nat.le_div_iff_mul_le hq.pos).mp hle
            rw [Nat.mul_comm] at this
            omega
        by_cases h : p * y > q * (a + 1)
        · rw [if_pos (decide_eq_true h)]
          have hle := hiff.mp h; omega
        · rw [if_neg (by simp [h])]
          have hgt : ¬ a + 1 ≤ (p * y) / q := fun hle => h (hiff.mpr hle)
          omega
    rw [hgen M (Nat.le_refl M)]
    omega
  have hc1_eq : c1 M N = natSum M (fun i => (q * (i + 1)) / p) := by
    suffices ∀ a, a ≤ M → natSum a (fun i => countRange N (fun j => decide (q * (i + 1) > p * j))) =
                          natSum a (fun i => (q * (i + 1)) / p) from this M (Nat.le_refl M)
    intro a ha
    induction a with
    | zero => rfl
    | succ a iha =>
      simp only [natSum, iha (by omega), hcount_div (a + 1) (by omega) ha]
  have hc2_eq : c2 M N = natSum N (fun j => (p * (j + 1)) / q) := by
    suffices ∀ b, b ≤ N → natSum b (fun j => countRange M (fun i => decide (p * (j + 1) > q * i))) =
                          natSum b (fun j => (p * (j + 1)) / q) from this N (Nat.le_refl N)
    intro b hb
    induction b with
    | zero => rfl
    | succ b ihb =>
      simp only [natSum, ihb (by omega), hcount_div2 (b + 1) (by omega) hb]
  rw [← hc1_eq, ← hc2_eq]
  exact hsum M N (Nat.le_refl M) (Nat.le_refl N)

/-- Law of Quadratic Reciprocity for odd primes `p, q`. -/
theorem legendre_reciprocity {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) :
    legendre (q : Int) p = (if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1) * legendre (p : Int) q := by
  by_cases heq : p = q
  · subst heq
    have h0 : legendre (p : Int) p = 0 := legendre_of_dvd hp.pos (Int.dvd_refl _)
    rw [h0, Int.mul_zero]
  · have hq_mod : q % p ≠ 0 := by
      intro h0
      rcases hq.2 p (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
      · exact hp.ne_one h1
      · exact heq h2
    have hp_mod : p % q ≠ 0 := by
      intro h0
      rcases hp.2 q (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
      · exact hq.ne_one h1
      · exact heq h2.symm
    have h1 := gauss_lemma hp hodd_p (q : Int) (by rw [modNat_ofNat]; exact hq_mod)
    have h2 := gauss_lemma hq hodd_q (p : Int) (by rw [modNat_ofNat]; exact hp_mod)
    rw [modNat_ofNat] at h1 h2
    have he1 := eisenstein_lemma hp hodd_p hodd_q hq_mod
    have he2 := eisenstein_lemma hq hodd_q hodd_p hp_mod
    have hlat := lattice_count hp hq heq hodd_p hodd_q
    rw [h1, h2, he1, he2]
    let s1 := natSum ((p - 1) / 2) (fun i => (q * (i + 1)) / p)
    let s2 := natSum ((q - 1) / 2) (fun j => (p * (j + 1)) / q)
    have hpar : (s1 + s2) % 2 = if p % 4 = 3 ∧ q % 4 = 3 then 1 else 0 := by
      rw [hlat]
      by_cases h33 : p % 4 = 3 ∧ q % 4 = 3
      · rw [if_pos h33]
        have hp1 : ((p - 1) / 2) % 2 = 1 := by omega
        have hq1 : ((q - 1) / 2) % 2 = 1 := by omega
        rw [Nat.mul_mod, hp1, hq1]
      · rw [if_neg h33]
        by_cases hp4 : p % 4 = 1
        · have hp0 : ((p - 1) / 2) % 2 = 0 := by omega
          rw [Nat.mul_mod, hp0, Nat.zero_mul]
        · have hq4 : q % 4 = 1 := by omega
          have hq0 : ((q - 1) / 2) % 2 = 0 := by omega
          rw [Nat.mul_mod, hq0, Nat.mul_zero]
    by_cases h33 : p % 4 = 3 ∧ q % 4 = 3
    · rw [if_pos h33] at hpar ⊢
      by_cases hs1 : s1 % 2 = 0
      · have hs2 : s2 % 2 ≠ 0 := by omega
        rw [if_pos hs1, if_neg hs2]; decide
      · have hs2 : s2 % 2 = 0 := by omega
        rw [if_neg hs1, if_pos hs2]; decide
    · rw [if_neg h33] at hpar ⊢
      by_cases hs1 : s1 % 2 = 0
      · have hs2 : s2 % 2 = 0 := by omega
        rw [if_pos hs1, if_pos hs2]; decide
      · have hs2 : s2 % 2 ≠ 0 := by omega
        rw [if_neg hs1, if_neg hs2]; decide

/-! ## Section 6: Jacobi Symbol for Odd Positive Integers -/

/-- Jacobi symbol `(a / n)` for odd positive `n`, defined by peeling off `minPrimeFactor n`. -/
def jacobi (a : Int) (n : Nat) : Int :=
  if _h : n < 2 then 1
  else
    let p := minPrimeFactor n
    legendre a p * jacobi a (n / p)
termination_by n
decreasing_by
  have hn2 : 2 ≤ n := by omega
  have hp : 2 ≤ minPrimeFactor n := (minPrimeFactor_prime hn2).1
  exact Nat.div_lt_self (by omega) (by omega)

theorem jacobi_one (a : Int) : jacobi a 1 = 1 := by
  unfold jacobi; simp

theorem jacobi_prime {p : Nat} (hp : IsPrime p) (a : Int) : jacobi a p = legendre a p := by
  unfold jacobi
  rw [dif_neg (by have := hp.1; omega)]
  dsimp only
  rw [minPrimeFactor_eq_self hp, Nat.div_self hp.pos, jacobi_one, Int.mul_one]

theorem jacobi_dvd_prime (a : Int) :
    ∀ (n : Nat), 0 < n → ∀ p, IsPrime p → p ∣ n →
    jacobi a n = legendre a p * jacobi a (n / p) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn p hp hdvd
    have hn2 : 2 ≤ n := Nat.le_trans hp.1 (Nat.le_of_dvd hn hdvd)
    conv => lhs; unfold jacobi
    rw [dif_neg (by omega)]
    dsimp only
    let q := minPrimeFactor n
    have hq : IsPrime q := minPrimeFactor_prime hn2
    have hqdvd : q ∣ n := minPrimeFactor_dvd hn2
    by_cases hpq : p = q
    · subst hpq; rfl
    · obtain ⟨k, hk⟩ := minPrimeFactor_dvd hn2
      have hp_dvd_k : p ∣ k := by
        have hpk : p ∣ q * k := hk ▸ hdvd
        rcases hp.dvd_mul hpk with h1 | h2
        · rcases hq.2 p h1 with h1' | h2'
          · exact absurd h1' hp.ne_one
          · exact absurd h2' hpq
        · exact h2
      have hk_eq : n / q = k := by rw [hk, Nat.mul_div_cancel_left k hq.pos]
      have hk_lt : k < n := by rw [← hk_eq]; exact Nat.div_lt_self hn hq.1
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hk; omega
        · exact hpos
      obtain ⟨m, hm⟩ := hdvd
      have hq_dvd_m : q ∣ m := by
        have hqm : q ∣ p * m := hm ▸ hqdvd
        rcases hq.dvd_mul hqm with h1 | h2
        · rcases hp.2 q h1 with h1' | h2'
          · exact absurd h1' hq.ne_one
          · exact absurd h2'.symm hpq
        · exact h2
      have hm_eq : n / p = m := by rw [hm, Nat.mul_div_cancel_left m hp.pos]
      have hm_lt : m < n := by rw [← hm_eq]; exact Nat.div_lt_self hn hp.1
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm; omega
        · exact hpos
      have hdiv_comm : m / q = k / p := by
        have h1 : q * (p * (k / p)) = n := by rw [Nat.mul_div_cancel' hp_dvd_k, ← hk]
        have h2 : p * (q * (m / q)) = n := by rw [Nat.mul_div_cancel' hq_dvd_m, ← hm]
        have h3 : (p * q) * (k / p) = (p * q) * (m / q) := by
          calc (p * q) * (k / p) = q * (p * (k / p)) := by
                rw [Nat.mul_comm p q, Nat.mul_assoc]
            _ = n := h1
            _ = p * (q * (m / q)) := h2.symm
            _ = (p * q) * (m / q) := (Nat.mul_assoc p q _).symm
        exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hq.pos) h3).symm
      rw [hk_eq, ih k hk_lt hk_pos p hp hp_dvd_k]
      rw [hm_eq, ih m hm_lt hm_pos q hq hq_dvd_m, hdiv_comm]
      rw [← Int.mul_assoc, Int.mul_comm (legendre a q) (legendre a p), Int.mul_assoc]

theorem jacobi_mul_right (a : Int) {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    jacobi a (m * n) = jacobi a m * jacobi a n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m < 2
    · have : m = 1 := by omega
      subst this
      simp [jacobi_one]
    · have hm2 : 2 ≤ m := by omega
      let p := minPrimeFactor m
      have hp : IsPrime p := minPrimeFactor_prime hm2
      have hpdvd : p ∣ m := minPrimeFactor_dvd hm2
      have hpmn : p ∣ m * n := Nat.dvd_trans hpdvd (Nat.dvd_mul_right m n)
      have hdiv : (m * n) / p = (m / p) * n := by
        obtain ⟨k, hk⟩ := hpdvd
        rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos]
      rw [jacobi_dvd_prime a (m * n) (Nat.mul_pos hm hn) p hp hpmn, hdiv]
      rw [jacobi_dvd_prime a m hm p hp hpdvd]
      have hlt : m / p < m := Nat.div_lt_self hm hp.1
      have hpos : 0 < m / p := by
        obtain ⟨k, hk⟩ := hpdvd
        rw [hk, Nat.mul_div_cancel_left _ hp.pos]
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hk; omega
        · exact hpos
      rw [ih (m / p) hlt hpos, Int.mul_assoc]

theorem jacobi_mod {n : Nat} (hn : 0 < n) {a b : Int} (h : a % (n : Int) = b % (n : Int)) :
    jacobi a n = jacobi b n := by
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    by_cases hn1 : n < 2
    · have : n = 1 := by omega
      subst this; simp [jacobi_one]
    · have hn2 : 2 ≤ n := by omega
      let p := minPrimeFactor n
      have hp : IsPrime p := minPrimeFactor_prime hn2
      have hpdvd : p ∣ n := minPrimeFactor_dvd hn2
      obtain ⟨k, hk⟩ := hpdvd
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hk; omega
        · exact hpos
      have hmod_p : a % (p : Int) = b % (p : Int) := by
        have hdvd_ab : (n : Int) ∣ (a - b) := Int.dvd_of_emod_eq_zero (by
          rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod])
        have hdvd_p : (p : Int) ∣ (a - b) := Int.dvd_trans (Int.ofNat_dvd.mpr ⟨k, hk⟩) hdvd_ab
        have hsub0 : (a - b) % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hdvd_p
        have h1 : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by have := hp.pos; omega)
        have h2 : a % (p : Int) < (p : Int) := Int.emod_lt_of_pos a (by have := hp.pos; omega)
        have h3 : 0 ≤ b % (p : Int) := Int.emod_nonneg b (by have := hp.pos; omega)
        have h4 : b % (p : Int) < (p : Int) := Int.emod_lt_of_pos b (by have := hp.pos; omega)
        rw [Int.sub_emod] at hsub0
        by_cases hge : a % (p : Int) ≥ b % (p : Int)
        · have : (a % (p : Int) - b % (p : Int)) % (p : Int) = a % (p : Int) - b % (p : Int) :=
            Int.emod_eq_of_lt (by omega) (by omega)
          omega
        · have hadd : (a % (p : Int) - b % (p : Int) + (p : Int)) % (p : Int) =
                      (a % (p : Int) - b % (p : Int)) % (p : Int) := Int.add_emod_right _ _
          have : (a % (p : Int) - b % (p : Int) + (p : Int)) % (p : Int) =
                 a % (p : Int) - b % (p : Int) + (p : Int) :=
            Int.emod_eq_of_lt (by omega) (by omega)
          omega
      have hmod_k : a % (k : Int) = b % (k : Int) := by
        have hdvd_ab : (n : Int) ∣ (a - b) := Int.dvd_of_emod_eq_zero (by
          rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod])
        have hdvd_k : (k : Int) ∣ (a - b) :=
          Int.dvd_trans (Int.ofNat_dvd.mpr ⟨p, by rw [Nat.mul_comm]; exact hk⟩) hdvd_ab
        have hsub0 : (a - b) % (k : Int) = 0 := Int.emod_eq_zero_of_dvd hdvd_k
        have h1 : 0 ≤ a % (k : Int) := Int.emod_nonneg a (by omega)
        have h2 : a % (k : Int) < (k : Int) := Int.emod_lt_of_pos a (by omega)
        have h3 : 0 ≤ b % (k : Int) := Int.emod_nonneg b (by omega)
        have h4 : b % (k : Int) < (k : Int) := Int.emod_lt_of_pos b (by omega)
        rw [Int.sub_emod] at hsub0
        by_cases hge : a % (k : Int) ≥ b % (k : Int)
        · have : (a % (k : Int) - b % (k : Int)) % (k : Int) = a % (k : Int) - b % (k : Int) :=
            Int.emod_eq_of_lt (by omega) (by omega)
          omega
        · have hadd : (a % (k : Int) - b % (k : Int) + (k : Int)) % (k : Int) =
                      (a % (k : Int) - b % (k : Int)) % (k : Int) := Int.add_emod_right _ _
          have : (a % (k : Int) - b % (k : Int) + (k : Int)) % (k : Int) =
                 a % (k : Int) - b % (k : Int) + (k : Int) :=
            Int.emod_eq_of_lt (by omega) (by omega)
          omega
      rw [hk, jacobi_mul_right a hp.pos hkpos, jacobi_mul_right b hp.pos hkpos]
      rw [jacobi_prime hp a, jacobi_prime hp b, legendre_mod hp.pos a b hmod_p]
      have hklt : k < n := by
        rw [hk]; exact lt_mul_of_two_le hp.1 hkpos
      rw [ih k hklt hkpos hmod_k]

theorem jacobi_mul_left {n : Nat} (hodd : n % 2 = 1) (a b : Int) :
    jacobi (a * b) n = jacobi a n * jacobi b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n < 2
    · have : n = 1 := by omega
      subst this; simp [jacobi_one]
    · have hn2 : 2 ≤ n := by omega
      let p := minPrimeFactor n
      have hp : IsPrime p := minPrimeFactor_prime hn2
      have hpdvd : p ∣ n := minPrimeFactor_dvd hn2
      obtain ⟨k, hk⟩ := hpdvd
      have hp_odd : p % 2 = 1 := odd_mul_left (hk ▸ hodd)
      have hk_odd : k % 2 = 1 := odd_mul_right (hk ▸ hodd)
      have hkpos : 0 < k := by omega
      have hklt : k < n := by rw [hk]; exact lt_mul_of_two_le hp.1 hkpos
      rw [hk, jacobi_mul_right (a * b) hp.pos hkpos, jacobi_mul_right a hp.pos hkpos,
          jacobi_mul_right b hp.pos hkpos]
      rw [jacobi_prime hp, jacobi_prime hp, jacobi_prime hp, legendre_mul hp hp_odd a b]
      rw [ih k hklt hk_odd]
      have : (legendre a p * legendre b p) * (jacobi a k * jacobi b k) =
             (legendre a p * jacobi a k) * (legendre b p * jacobi b k) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (legendre b p), Int.mul_comm (legendre b p) (jacobi a k),
            Int.mul_assoc, ← Int.mul_assoc]
      exact this

theorem jacobi_sq_ne_neg_one {n : Nat} (hodd : n % 2 = 1) {a x : Int}
    (h : (x * x) % (n : Int) = a % (n : Int)) :
    jacobi a n ≠ -1 := by
  have hpos : 0 < n := by omega
  rw [← jacobi_mod hpos h, jacobi_mul_left hodd x x]
  have hval : jacobi x n = 0 ∨ jacobi x n = 1 ∨ jacobi x n = -1 := by
    clear h a
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn1 : n < 2
      · have : n = 1 := by omega
        subst this; simp [jacobi_one]
      · have hn2 : 2 ≤ n := by omega
        let p := minPrimeFactor n
        have hp : IsPrime p := minPrimeFactor_prime hn2
        obtain ⟨k, hk⟩ := minPrimeFactor_dvd hn2
        have hk_odd : k % 2 = 1 := odd_mul_right (hk ▸ hodd)
        have hkpos : 0 < k := by omega
        have hklt : k < n := by rw [hk]; exact lt_mul_of_two_le hp.1 hkpos
        rw [hk, jacobi_mul_right x hp.pos hkpos, jacobi_prime hp]
        have hlp : legendre x p = 0 ∨ legendre x p = 1 ∨ legendre x p = -1 := by
          unfold legendre; dsimp only
          split
          · left; rfl
          · split
            · right; left; rfl
            · right; right; rfl
        rcases hlp with h1 | h1 | h1 <;> rcases ih k hklt hk_odd hkpos with h2 | h2 | h2 <;>
          simp [h1, h2]
  rcases hval with hv | hv | hv <;> simp [hv]

theorem jacobi_neg_one {n : Nat} (hodd : n % 2 = 1) :
    jacobi (-1) n = if n % 4 = 1 then 1 else -1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n < 2
    · have : n = 1 := by omega
      subst this; simp [jacobi_one]
    · have hn2 : 2 ≤ n := by omega
      let p := minPrimeFactor n
      have hp : IsPrime p := minPrimeFactor_prime hn2
      obtain ⟨k, hk⟩ := minPrimeFactor_dvd hn2
      have hk : n = p * k := hk
      have hp_odd : p % 2 = 1 := odd_mul_left (hk ▸ hodd)
      have hk_odd : k % 2 = 1 := odd_mul_right (hk ▸ hodd)
      have hkpos : 0 < k := by omega
      have hklt : k < n := by rw [hk]; exact lt_mul_of_two_le hp.1 hkpos
      rw [hk, jacobi_mul_right (-1) hp.pos hkpos, jacobi_prime hp, legendre_neg_one hp hp_odd,
          ih k hklt hk_odd]
      have hmod4 : (p * k) % 4 = ((p % 4) * (k % 4)) % 4 := Nat.mul_mod p k 4
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have hk4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
      rcases hp4 with hp4 | hp4 <;> rcases hk4 with hk4 | hk4 <;>
        simp [hp4, hk4, hmod4]

theorem jacobi_two {n : Nat} (hodd : n % 2 = 1) :
    jacobi 2 n = if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n < 2
    · have : n = 1 := by omega
      subst this; simp [jacobi_one]
    · have hn2 : 2 ≤ n := by omega
      let p := minPrimeFactor n
      have hp : IsPrime p := minPrimeFactor_prime hn2
      obtain ⟨k, hk⟩ := minPrimeFactor_dvd hn2
      have hk : n = p * k := hk
      have hp_odd : p % 2 = 1 := odd_mul_left (hk ▸ hodd)
      have hk_odd : k % 2 = 1 := odd_mul_right (hk ▸ hodd)
      have hkpos : 0 < k := by omega
      have hklt : k < n := by rw [hk]; exact lt_mul_of_two_le hp.1 hkpos
      rw [hk, jacobi_mul_right 2 hp.pos hkpos, jacobi_prime hp, legendre_two hp hp_odd,
          ih k hklt hk_odd]
      have hmod8 : (p * k) % 8 = ((p % 8) * (k % 8)) % 8 := Nat.mul_mod p k 8
      have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
      have hk8 : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
      rcases hp8 with hp8 | hp8 | hp8 | hp8 <;>
      rcases hk8 with hk8 | hk8 | hk8 | hk8 <;>
        simp [hp8, hk8, hmod8]

/-- Law of Quadratic Reciprocity for arbitrary odd positive integers `m, n`. -/
theorem jacobi_reciprocity {m n : Nat} (hm : m % 2 = 1) (hn : n % 2 = 1) :
    jacobi (m : Int) n = (if m % 4 = 3 ∧ n % 4 = 3 then -1 else 1) * jacobi (n : Int) m := by
  -- First induct on m, then on n
  induction m using Nat.strongRecOn generalizing n with
  | ind m ihm =>
    by_cases hm1 : m < 2
    · have : m = 1 := by omega
      subst this
      simp only [jacobi_one, Int.mul_one]
      have h1 : jacobi 1 n = 1 := by
        clear hm1 ihm
        induction n using Nat.strongRecOn with
        | ind n ihn =>
          by_cases hn1 : n < 2
          · have : n = 1 := by omega
            subst this; exact jacobi_one 1
          · have hn2 : 2 ≤ n := by omega
            let p := minPrimeFactor n
            have hp : IsPrime p := minPrimeFactor_prime hn2
            obtain ⟨k, hk⟩ := minPrimeFactor_dvd hn2
            have hk : n = p * k := hk
            have hk_odd : k % 2 = 1 := odd_mul_right (hk ▸ hn)
            have hkpos : 0 < k := by omega
            have hklt : k < n := by rw [hk]; exact lt_mul_of_two_le hp.1 hkpos
            rw [hk, jacobi_mul_right 1 hp.pos hkpos, jacobi_prime hp, legendre_one hp,
                ihn k hklt hk_odd, Int.one_mul]
      change jacobi 1 n = (if 1 % 4 = 3 ∧ n % 4 = 3 then -1 else 1)
      rw [h1]; simp
    · have hm2 : 2 ≤ m := by omega
      let p := minPrimeFactor m
      have hp : IsPrime p := minPrimeFactor_prime hm2
      obtain ⟨k, hk⟩ := minPrimeFactor_dvd hm2
      have hk : m = p * k := hk
      have hp_odd : p % 2 = 1 := odd_mul_left (hk ▸ hm)
      have hk_odd : k % 2 = 1 := odd_mul_right (hk ▸ hm)
      have hkpos : 0 < k := by omega
      have hklt : k < m := by rw [hk]; exact lt_mul_of_two_le hp.1 hkpos
      -- First prove reciprocity for prime p against arbitrary odd n:
      have hprime_n : ∀ r, r % 2 = 1 →
          jacobi (p : Int) r = (if p % 4 = 3 ∧ r % 4 = 3 then -1 else 1) * jacobi (r : Int) p := by
        intro r hr
        induction r using Nat.strongRecOn with
        | ind r ihr =>
          by_cases hr1 : r < 2
          · have : r = 1 := by omega
            subst this
            change jacobi (p : Int) 1 = (if p % 4 = 3 ∧ 1 % 4 = 3 then -1 else 1) * jacobi 1 p
            rw [jacobi_one, jacobi_prime hp, legendre_one hp]; simp
          · have hr2 : 2 ≤ r := by omega
            let q := minPrimeFactor r
            have hq : IsPrime q := minPrimeFactor_prime hr2
            obtain ⟨s, hs⟩ := minPrimeFactor_dvd hr2
            have hs : r = q * s := hs
            have hq_odd : q % 2 = 1 := odd_mul_left (hs ▸ hr)
            have hs_odd : s % 2 = 1 := odd_mul_right (hs ▸ hr)
            have hspos : 0 < s := by omega
            have hslt : s < r := by rw [hs]; exact lt_mul_of_two_le hq.1 hspos
            rw [hs, jacobi_mul_right (p : Int) hq.pos hspos, Int.natCast_mul,
                jacobi_mul_left hp_odd (q : Int) (s : Int)]
            rw [jacobi_prime hq, jacobi_prime hp (q : Int), legendre_reciprocity hq hp hq_odd hp_odd]
            rw [ihr s hslt hs_odd]
            have hmod4 : (q * s) % 4 = ((q % 4) * (s % 4)) % 4 := Nat.mul_mod q s 4
            have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
            have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
            have hs4 : s % 4 = 1 ∨ s % 4 = 3 := by omega
            rcases hp4 with hp4 | hp4 <;> rcases hq4 with hq4 | hq4 <;> rcases hs4 with hs4 | hs4 <;>
              simp [hp4, hq4, hs4, hmod4, Int.mul_assoc, Int.mul_neg, Int.neg_mul, Int.neg_neg]
      rw [hk, Int.natCast_mul, jacobi_mul_left hn (p : Int) (k : Int),
          jacobi_mul_right (n : Int) hp.pos hkpos]
      rw [hprime_n n hn, ihm k hklt hk_odd hn]
      have hmod4 : (p * k) % 4 = ((p % 4) * (k % 4)) % 4 := Nat.mul_mod p k 4
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have hk4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
      have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases hp4 with hp4 | hp4 <;> rcases hk4 with hk4 | hk4 <;> rcases hn4 with hn4 | hn4 <;>
        simp [hp4, hk4, hn4, hmod4, Int.mul_assoc, Int.mul_neg, Int.neg_mul, Int.neg_neg]

end Erdos677K3K4
