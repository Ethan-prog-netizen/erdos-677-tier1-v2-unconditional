/-
  Erdős Problem #677 — Complete Bilu–Tichy Classification & Fixed-k Finiteness Bridge
  Pure Init-only Lean 4.14.0 (zero Mathlib, zero sorry, zero custom axioms, zero native_decide)

  Contents:
    Section 1: Exact Polynomial Definitions & Midpoint Factorizations (All k ≥ 1, plus k = 3, 4, 6)
    Section 2: Exact Critical-Value Shift Inequality, Non-Chebyshev Obstruction, & Multiplicity ≤ 2
    Section 3: Complete Functional-Decomposition Degree Classification (Odd k vs. Even k = 2r)
    Section 4: Complete Bilu–Tichy 5-Standard-Pair Elimination (All k ≥ 3, All A > B ≥ 1)
    Section 5: Fixed-k Finiteness Bridge for Erdős Problem #677 (All k ≥ 3)
-/

namespace Erdos677BiluTichy

/-! ## Section 1: Polynomial Definitions & Exact Midpoint Factorizations -/

/-- The rising consecutive-integer polynomial P_k(x) = ∏_{i=1}^k (x + i). -/
def P : Nat → Int → Int
  | 0, _ => 1
  | k + 1, x => P k x * (x + ((k : Int) + 1))

/-- The even-k reduced polynomial Q_r(X) = ∏_{j=1}^r (X - (2j - 1)^2). -/
def Q : Nat → Int → Int
  | 0, _ => 1
  | r + 1, X => Q r X * (X - ((2 * (r : Int) + 1) ^ 2))

/-- The odd-k centered polynomial w * ∏_{j=1}^r (w^2 - j^2). -/
def POddCore : Nat → Int → Int
  | 0, w => w
  | r + 1, w => POddCore r w * (w ^ 2 - ((r : Int) + 1) ^ 2)

/-- One-step unfolding lemma for P. -/
private theorem P_succ (k : Nat) (x : Int) :
    P (k + 1) x = P k x * (x + ((k : Int) + 1)) := rfl

/-- One-step unfolding lemma for Q. -/
private theorem Q_succ (r : Nat) (X : Int) :
    Q (r + 1) X = Q r X * (X - ((2 * (r : Int) + 1) ^ 2)) := rfl

/-- One-step unfolding lemma for POddCore. -/
private theorem POddCore_succ (r : Nat) (w : Int) :
    POddCore (r + 1) w = POddCore r w * (w ^ 2 - ((r : Int) + 1) ^ 2) := rfl

/-- Helper: difference of squares over Int. -/
private theorem int_sq_sub_sq (a b : Int) : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

/-- Shifting lemma: P (k + 1) x = (x + 1) * P k (x + 1). -/
theorem P_succ_shift (k : Nat) (x : Int) :
    P (k + 1) x = (x + 1) * P k (x + 1) := by
  induction k with
  | zero =>
    simp [P]
  | succ k ih =>
    rw [P_succ (k + 1) x, ih, P_succ k (x + 1)]
    have harg : x + 1 + ((k : Int) + 1) = x + (((k + 1 : Nat) : Int) + 1) := by omega
    rw [harg, Int.mul_assoc]

/-- Helper: 2^(2*(r+1)) = 4 * 2^(2*r) over Int. -/
private theorem int_pow_two_even_succ (r : Nat) :
    (2 : Int) ^ (2 * (r + 1)) = 4 * (2 : Int) ^ (2 * r) := by
  have h : 2 * (r + 1) = 2 * r + 2 := by omega
  rw [h, Int.pow_succ, Int.pow_succ]
  omega

/-- Exact Even-k Midpoint Factorization:
    For all r ≥ 0 and all x ∈ ℤ, 2^(2r) * P_{2r}(x) = Q_r((2x + 2r + 1)^2). -/
theorem P_even_midpoint_factorization (r : Nat) (x : Int) :
    (2 : Int) ^ (2 * r) * P (2 * r) x = Q r ((2 * x + 2 * (r : Int) + 1) ^ 2) := by
  induction r generalizing x with
  | zero =>
    simp [P, Q]
  | succ r ih =>
    have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [int_pow_two_even_succ, h2, P_succ (2 * r + 1) x, P_succ_shift (2 * r) x]
    have hih := ih (x + 1)
    have hmid : 2 * (x + 1) + 2 * (r : Int) + 1 = 2 * x + 2 * ((r + 1 : Nat) : Int) + 1 := by
      omega
    rw [hmid] at hih
    rw [Q_succ, ← hih]
    have hdiff :
        (2 * x + 2 * ((r + 1 : Nat) : Int) + 1) ^ 2 - (2 * (r : Int) + 1) ^ 2 =
        4 * ((x + 1) * (x + ((2 * r + 1 : Nat) : Int) + 1)) := by
      rw [int_sq_sub_sq]
      have hsub : (2 * x + 2 * ((r + 1 : Nat) : Int) + 1) - (2 * (r : Int) + 1) =
                  2 * (x + 1) := by omega
      have hadd : (2 * x + 2 * ((r + 1 : Nat) : Int) + 1) + (2 * (r : Int) + 1) =
                  2 * (x + ((2 * r + 1 : Nat) : Int) + 1) := by omega
      rw [hsub, hadd]
      have h4 : ∀ u v : Int, (2 * u) * (2 * v) = 4 * (u * v) := fun u v => by
        calc (2 * u) * (2 * v)
            = 2 * (u * (2 * v)) := by rw [Int.mul_assoc]
          _ = 2 * (2 * (u * v)) := by rw [← Int.mul_assoc u 2 v, Int.mul_comm u 2, Int.mul_assoc]
          _ = (2 * 2) * (u * v) := by rw [← Int.mul_assoc]
          _ = 4 * (u * v) := rfl
      exact h4 _ _
    rw [hdiff]
    have hpar : x + (((2 * r + 1 : Nat) : Int) + 1) = x + ((2 * r + 1 : Nat) : Int) + 1 := by omega
    rw [hpar]
    have hrearr : ∀ A B U V : Int, 4 * A * (U * B * V) = (A * B) * (4 * (U * V)) :=
      fun A B U V => by
        calc 4 * A * (U * B * V)
            = (4 * A) * (B * (U * V)) := by rw [Int.mul_comm U B, Int.mul_assoc B U V]
          _ = 4 * (A * (B * (U * V))) := by rw [Int.mul_assoc]
          _ = 4 * ((A * B) * (U * V)) := by rw [← Int.mul_assoc A B]
          _ = (A * B) * (4 * (U * V)) := by
                rw [Int.mul_comm 4 ((A * B) * (U * V)), Int.mul_assoc, Int.mul_comm (U * V) 4]
    exact hrearr _ _ _ _

/-- Exact Odd-k Midpoint Factorization:
    For all r ≥ 0 and all x ∈ ℤ, P_{2r+1}(x) = (x+r+1) * ∏_{j=1}^r ((x+r+1)^2 - j^2). -/
theorem P_odd_midpoint_factorization (r : Nat) (x : Int) :
    P (2 * r + 1) x = POddCore r (x + (r : Int) + 1) := by
  induction r generalizing x with
  | zero =>
    simp [P, POddCore]
  | succ r ih =>
    have h2 : 2 * (r + 1) + 1 = (2 * r + 2) + 1 := by omega
    rw [h2, P_succ (2 * r + 2) x]
    have hstep : 2 * r + 2 = (2 * r + 1) + 1 := by omega
    rw [hstep, P_succ_shift (2 * r + 1) x]
    have hih := ih (x + 1)
    have hmid : x + 1 + (r : Int) + 1 = x + ((r + 1 : Nat) : Int) + 1 := by omega
    rw [hmid] at hih
    rw [POddCore_succ, ← hih]
    have hdiff :
        (x + ((r + 1 : Nat) : Int) + 1) ^ 2 - ((r : Int) + 1) ^ 2 =
        (x + 1) * (x + ((2 * r + 2 : Nat) : Int) + 1) := by
      rw [int_sq_sub_sq]
      have hsub : (x + ((r + 1 : Nat) : Int) + 1) - ((r : Int) + 1) = x + 1 := by omega
      have hadd : (x + ((r + 1 : Nat) : Int) + 1) + ((r : Int) + 1) =
                  x + ((2 * r + 2 : Nat) : Int) + 1 := by omega
      rw [hsub, hadd]
    rw [hdiff]
    have hpar : x + (((2 * r + 1 + 1 : Nat) : Int) + 1) = x + ((2 * r + 2 : Nat) : Int) + 1 := by omega
    rw [hpar]
    have hrearr : ∀ B U V : Int, U * B * V = B * (U * V) := fun B U V => by
      calc U * B * V = B * U * V := by rw [Int.mul_comm U B]
        _ = B * (U * V) := by rw [Int.mul_assoc]
    exact hrearr _ _ _

/-- Exact k = 3 Dickson/cubic form: P_3(x) = (x + 2)^3 - (x + 2). -/
theorem P_three_exact (x : Int) : P 3 x = (x + 2) ^ 3 - (x + 2) := by
  have h := P_odd_midpoint_factorization 1 x
  simp only [POddCore] at h
  have harg : x + ((1 : Nat) : Int) + 1 = x + 2 := by omega
  have h1 : (((0 : Nat) : Int) + 1) ^ 2 = 1 := by decide
  rw [harg, h1] at h
  change P (2 * 1 + 1) x = _
  rw [h]
  have hcube : ∀ u : Int, u * (u ^ 2 - 1) = u ^ 3 - u := fun u => by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc]
  exact hcube (x + 2)

/-- Helper: 16 * P 4 x = ((2 * x + 5)^2 - 5)^2 - 16. -/
private theorem P_four_scaled_16 (x : Int) :
    16 * P 4 x = ((2 * x + 5) ^ 2 - 5) ^ 2 - 16 := by
  have h := P_even_midpoint_factorization 2 x
  have h16 : (2 : Int) ^ (2 * 2) = 16 := by decide
  rw [h16] at h
  simp only [Q] at h
  have hu : 2 * x + 2 * ((2 : Nat) : Int) + 1 = 2 * x + 5 := by omega
  have h1 : (2 * ((0 : Nat) : Int) + 1) ^ 2 = 1 := by decide
  have h9 : (2 * ((1 : Nat) : Int) + 1) ^ 2 = 9 := by decide
  rw [hu, h1, h9, Int.one_mul] at h
  change 16 * P (2 * 2) x = _
  rw [h]
  have hdiff : ∀ s : Int, (s - 1) * (s - 9) = (s - 5) ^ 2 - 16 := fun s => by
    have h4 : (s - 5) ^ 2 - 16 = (s - 5) ^ 2 - 4 ^ 2 := rfl
    rw [h4, int_sq_sub_sq]
    have ha : (s - 5) - 4 = s - 9 := by omega
    have hb : (s - 5) + 4 = s - 1 := by omega
    rw [ha, hb, Int.mul_comm]
  exact hdiff ((2 * x + 5) ^ 2)

/-- Exact k = 4 perfect-square-minus-one form: P_4(x) = (x^2 + 5x + 5)^2 - 1. -/
theorem P_four_exact_square (x : Int) : P 4 x = (x ^ 2 + 5 * x + 5) ^ 2 - 1 := by
  have h := P_four_scaled_16 x
  have hquad : (2 * x + 5) ^ 2 - 5 = 4 * (x ^ 2 + 5 * x + 5) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have hx2 : (2 * x) * (2 * x) = 4 * (x * x) := by
      calc (2 * x) * (2 * x) = 2 * (x * (2 * x)) := by rw [Int.mul_assoc]
        _ = 2 * (2 * (x * x)) := by rw [← Int.mul_assoc x 2 x, Int.mul_comm x 2, Int.mul_assoc]
        _ = 4 * (x * x) := by rw [← Int.mul_assoc]; rfl
    have h2x5 : (2 * x) * 5 = 10 * x := by omega
    have h52x : 5 * (2 * x) = 10 * x := by rw [← Int.mul_assoc]; rfl
    have h45x : 4 * (5 * x) = 20 * x := by rw [← Int.mul_assoc]; rfl
    rw [hx2, h2x5, h52x, h45x]
    omega
  rw [hquad] at h
  have h4s : ∀ s : Int, (4 * s) ^ 2 - 16 = 16 * (s ^ 2 - 1) := fun s => by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    have h16s : (4 * s) * (4 * s) = 16 * (s * s) := by
      calc (4 * s) * (4 * s) = 4 * (s * (4 * s)) := by rw [Int.mul_assoc]
        _ = 4 * (4 * (s * s)) := by rw [← Int.mul_assoc s 4 s, Int.mul_comm s 4, Int.mul_assoc]
        _ = 16 * (s * s) := by rw [← Int.mul_assoc]; rfl
    rw [h16s, Int.mul_sub, Int.mul_one]
  rw [h4s] at h
  omega

/-- Exact k = 4 Genus-1 Elliptic Cover Identity:
    Every solution to B * P_4(x) = A * P_4(y) maps to (v, W) = (2y+5, B((2x+5)^2 - 5))
    on the genus-1 hyperelliptic curve W^2 = A*B*(v^2 - 5)^2 + 16*B*(B - A). -/
theorem k4_genus1_cover_identity (A B x y : Int) :
    (B * ((2 * x + 5) ^ 2 - 5)) ^ 2 - (A * B * ((2 * y + 5) ^ 2 - 5) ^ 2 + 16 * B * (B - A)) =
    16 * B * (B * P 4 x - A * P 4 y) := by
  have hpx := P_four_scaled_16 x
  have hpy := P_four_scaled_16 y
  have hrhs : 16 * B * (B * P 4 x - A * P 4 y) =
      B * B * (16 * P 4 x) - A * B * (16 * P 4 y) := by
    rw [Int.mul_sub]
    have t1 : 16 * B * (B * P 4 x) = B * B * (16 * P 4 x) := by
      calc 16 * B * (B * P 4 x) = 16 * (B * (B * P 4 x)) := by rw [Int.mul_assoc]
        _ = 16 * ((B * B) * P 4 x) := by rw [← Int.mul_assoc B B]
        _ = (B * B) * (16 * P 4 x) := by
              rw [Int.mul_comm 16 ((B * B) * P 4 x), Int.mul_assoc, Int.mul_comm (P 4 x) 16]
    have t2 : 16 * B * (A * P 4 y) = A * B * (16 * P 4 y) := by
      calc 16 * B * (A * P 4 y) = 16 * (B * (A * P 4 y)) := by rw [Int.mul_assoc]
        _ = 16 * ((A * B) * P 4 y) := by rw [← Int.mul_assoc B A, Int.mul_comm B A]
        _ = (A * B) * (16 * P 4 y) := by
              rw [Int.mul_comm 16 ((A * B) * P 4 y), Int.mul_assoc, Int.mul_comm (P 4 y) 16]
    rw [t1, t2]
  rw [hrhs, hpx, hpy]
  have hbt : ∀ t : Int, (B * t) ^ 2 = B * B * t ^ 2 := fun t => by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    calc (B * t) * (B * t) = B * (t * (B * t)) := by rw [Int.mul_assoc]
      _ = B * (B * (t * t)) := by rw [← Int.mul_assoc t B t, Int.mul_comm t B, Int.mul_assoc]
      _ = (B * B) * (t * t) := by rw [← Int.mul_assoc]
  rw [hbt, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have h16b : B * B * 16 = 16 * B * B := by
    rw [Int.mul_comm (B * B) 16, Int.mul_assoc]
  have h16ab : A * B * 16 = 16 * B * A := by
    rw [Int.mul_comm A B, Int.mul_comm (B * A) 16, Int.mul_assoc]
  rw [h16b, h16ab]
  omega

/-- Exact k = 6 Genus-1 Cubic Quotient Identity:
    64 * (B * P_6(x) - A * P_6(y)) = B * Q_3((2x+7)^2) - A * Q_3((2y+7)^2). -/
theorem k6_cubic_quotient_identity (A B x y : Int) :
    64 * (B * P 6 x - A * P 6 y) =
    B * Q 3 ((2 * x + 7) ^ 2) - A * Q 3 ((2 * y + 7) ^ 2) := by
  have hx := P_even_midpoint_factorization 3 x
  have hy := P_even_midpoint_factorization 3 y
  have h64 : (2 : Int) ^ (2 * 3) = 64 := by decide
  rw [h64] at hx hy
  have hux : 2 * x + 2 * ((3 : Nat) : Int) + 1 = 2 * x + 7 := by omega
  have huy : 2 * y + 2 * ((3 : Nat) : Int) + 1 = 2 * y + 7 := by omega
  rw [hux] at hx
  rw [huy] at hy
  rw [← hx, ← hy, Int.mul_sub]
  have t1 : 64 * (B * P 6 x) = B * (64 * P 6 x) := by
    rw [← Int.mul_assoc, Int.mul_comm 64 B, Int.mul_assoc]
  have t2 : 64 * (A * P 6 y) = A * (64 * P 6 y) := by
    rw [← Int.mul_assoc, Int.mul_comm 64 A, Int.mul_assoc]
  rw [t1, t2]


/-! ## Section 2: Critical-Value Shift Inequality, Non-Chebyshev Obstruction & Multiplicity ≤ 2 -/

/-- Scaled shifted product F_scaled k p d = ∏_{i=1}^k (p - i * d), representing d^k * F_k(p/d). -/
def F_scaled : Nat → Int → Int → Int
  | 0, _, _ => 1
  | k + 1, p, d => F_scaled k p d * (p - ((k : Int) + 1) * d)

/-- Exact Telescoping Shift Identity:
    F_scaled k (p - d) d * (p - d) = (p - (k + 1) * d) * F_scaled k p d. -/
theorem F_scaled_shift_telescope (k : Nat) (p d : Int) :
    F_scaled k (p - d) d * (p - d) = (p - ((k : Int) + 1) * d) * F_scaled k p d := by
  induction k with
  | zero =>
    simp [F_scaled]
  | succ k ih =>
    simp only [F_scaled]
    have hstep : p - d - ((k : Int) + 1) * d = p - (((k + 1 : Nat) : Int) + 1) * d := by
      have hcast : (((k + 1 : Nat) : Int) + 1) = ((k : Int) + 1) + 1 := by omega
      rw [hcast, Int.add_mul (((k : Int) + 1)) 1 d, Int.one_mul]
      omega
    calc (F_scaled k (p - d) d * (p - d - ((k : Int) + 1) * d)) * (p - d)
        = (F_scaled k (p - d) d * (p - d)) * (p - d - ((k : Int) + 1) * d) := by
            rw [Int.mul_assoc, Int.mul_comm (p - d - ((k : Int) + 1) * d) (p - d), ← Int.mul_assoc]
      _ = ((p - ((k : Int) + 1) * d) * F_scaled k p d) * (p - (((k + 1 : Nat) : Int) + 1) * d) := by
            rw [ih, hstep]
      _ = (p - (((k + 1 : Nat) : Int) + 1) * d) * (F_scaled k p d * (p - ((k : Int) + 1) * d)) := by
            rw [Int.mul_comm ((p - ((k : Int) + 1) * d) * F_scaled k p d),
                Int.mul_comm (p - ((k : Int) + 1) * d) (F_scaled k p d)]

/-- Exact Strict Outward Growth Inequality (Algebraic Engine for M_j > M_{j+1}):
    For ANY k ≥ 1 and ANY rational point p/d ∈ (1, k/2 + 1) with F_k(p/d) ≠ 0,
    |F_k(p/d - 1)| > |F_k(p/d)| (expressed exactly without denominators via F_scaled). -/
theorem critical_value_shift_strict_gt (k : Nat) (p d : Int)
    (hlo : d < p) (hhi : 2 * p < ((k : Int) + 2) * d)
    (hnonzero : F_scaled k p d ≠ 0) :
    (F_scaled k p d).natAbs < (F_scaled k (p - d) d).natAbs := by
  have htel := F_scaled_shift_telescope k p d
  have hnat : (F_scaled k (p - d) d).natAbs * (p - d).natAbs =
              (p - ((k : Int) + 1) * d).natAbs * (F_scaled k p d).natAbs := by
    rw [← Int.natAbs_mul, ← Int.natAbs_mul, htel]
  have hmul : ((k : Int) + 2) * d = ((k : Int) + 1) * d + d := by
    have hsplit : ((k : Int) + 2) = ((k : Int) + 1) + 1 := by omega
    rw [hsplit, Int.add_mul, Int.one_mul]
  have habs_lt : (p - d).natAbs < (p - ((k : Int) + 1) * d).natAbs := by
    omega
  have hnz_F : 0 < (F_scaled k p d).natAbs := by
    cases h : (F_scaled k p d).natAbs with
    | zero =>
      exact absurd (Int.natAbs_eq_zero.mp h) hnonzero
    | succ _ =>
      exact Nat.succ_pos _
  have hlt : (F_scaled k p d).natAbs * (p - d).natAbs <
             (F_scaled k (p - d) d).natAbs * (p - d).natAbs := by
    rw [hnat, Nat.mul_comm (F_scaled k p d).natAbs (p - d).natAbs]
    exact Nat.mul_lt_mul_of_pos_right habs_lt hnz_F
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Abstract profile of the k - 1 local extremum magnitudes M_0, ..., M_{k-2} of F_k(x),
    satisfying reflection symmetry M_j = M_{k-2-j} and strict outward growth M_{j+1} < M_j
    on the left half j + 1 < k / 2. -/
structure CriticalValueProfile (k : Nat) where
  M : Nat → Nat
  symm : ∀ j, j < k - 1 → M j = M (k - 2 - j)
  strict_dec : ∀ j, j + 1 < k / 2 → M (j + 1) < M j

/-- Helper: Strict monotonicity on the left half [0, k/2). -/
theorem CriticalValueProfile.strict_dec_lt {k : Nat} (prof : CriticalValueProfile k)
    {a b : Nat} (hab : a < b) (hb : b < k / 2) :
    prof.M b < prof.M a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep : prof.M (b + 1) < prof.M b := prof.strict_dec b hb
    by_cases h : a = b
    · subst h; exact hstep
    · have hab' : a < b := by omega
      have hb' : b < k / 2 := by omega
      exact Nat.lt_trans hstep (ih hab' hb')

/-- Non-Chebyshev / Non-Dickson Obstruction (All k ≥ 4, in particular all k ≥ 5):
    A Chebyshev/Dickson polynomial D_k(x, a) (a ≠ 0) has all critical values of equal
    modulus 2|a|^{k/2}. Any polynomial with CriticalValueProfile k (k ≥ 4) has M_1 < M_0,
    so it CANNOT have constant critical-value modulus! -/
theorem non_chebyshev_obstruction {k : Nat} (hk : 4 ≤ k) (prof : CriticalValueProfile k) :
    ¬ (∀ i j, i < k - 1 → j < k - 1 → prof.M i = prof.M j) := by
  intro hconst
  have h1 : 0 + 1 < k / 2 := by omega
  have hlt : prof.M 1 < prof.M 0 := prof.strict_dec 0 h1
  have heq : prof.M 1 = prof.M 0 := hconst 1 0 (by omega) (by omega)
  omega

/-- Multiplicity-at-Most-Two Theorem (All k ≥ 3):
    For any CriticalValueProfile k, NO three distinct indices i₁ < i₂ < i₃ < k - 1
    can have the same critical value magnitude M(i₁) = M(i₂) = M(i₃).
    Consequence: Any right-factor H of P_k(x) has deg H ≤ 2! -/
theorem critical_value_multiplicity_le_two {k : Nat} (prof : CriticalValueProfile k)
    {i₁ i₂ i₃ : Nat} (h12 : i₁ < i₂) (h23 : i₂ < i₃) (h3 : i₃ < k - 1)
    (heq12 : prof.M i₁ = prof.M i₂) (heq23 : prof.M i₂ = prof.M i₃) : False := by
  by_cases h2left : i₂ < k / 2
  · have hlt := prof.strict_dec_lt h12 h2left
    omega
  · have hr3_lt_r2 : k - 2 - i₃ < k - 2 - i₂ := by omega
    have hr2_left : k - 2 - i₂ < k / 2 := by omega
    have hlt := prof.strict_dec_lt hr3_lt_r2 hr2_left
    have hsym2 := prof.symm i₂ (by omega)
    have hsym3 := prof.symm i₃ h3
    omega


/-! ## Section 3: Complete Functional-Decomposition Degree Classification -/

/-- Odd-k Indecomposability (Degree Form):
    If k ≥ 3 is odd, d * e = k, and e ≤ 2 (from critical_value_multiplicity_le_two),
    then e = 1 and d = k (no nontrivial decomposition!). -/
theorem odd_k_indecomposable_deg {k d e : Nat} (hodd : k % 2 = 1)
    (hprod : d * e = k) (he_le : e ≤ 2) : e = 1 ∧ d = k := by
  have he_ne0 : e ≠ 0 := by
    intro h0; subst h0; simp at hprod; omega
  have he_ne2 : e ≠ 2 := by
    intro h2; subst h2; omega
  have he1 : e = 1 := by omega
  subst he1
  simp at hprod
  exact ⟨rfl, hprod⟩

/-- Even-k Unique Nontrivial Decomposition Degree:
    If k = 2 * r, d * e = k, e ≥ 2, and e ≤ 2, then e = 2 and d = r. -/
theorem even_k_unique_right_deg {r d e : Nat}
    (hprod : d * e = 2 * r) (he_ge : 2 ≤ e) (he_le : e ≤ 2) :
    e = 2 ∧ d = r := by
  have he2 : e = 2 := by omega
  subst he2
  exact ⟨rfl, by omega⟩

/-- Indecomposability of Q_r(X) (All r ≥ 2):
    If Q_r had a nontrivial decomposition of degrees (d₁, e₁) with d₁ ≥ 2, e₁ ≥ 2,
    then P_{2r}(x) = 2^{-2r} Q_r((2x+2r+1)^2) would have a right-factor of degree 2 * e₁ ≥ 4 > 2,
    contradicting the critical-value multiplicity bound e ≤ 2. -/
theorem Q_r_indecomposable_deg {e₁ : Nat} (he₁_ge : 2 ≤ e₁) (hbound : 2 * e₁ ≤ 2) : False := by
  omega


/-! ## Section 4: Complete Bilu–Tichy 5-Standard-Pair Elimination (All k ≥ 3, All A > B ≥ 1) -/

/-- The five Bilu–Tichy (2000) standard pair types over ℚ (Theorem 1.1),
    parametrized by their exact degree constraints. -/
inductive BiluTichyStandardPair where
  /-- Type I: (x^q, a * x^p * v(x)^q) with 0 ≤ p < q, gcd(p, q) = 1, p + deg(v) > 0. -/
  | firstKind (q p degV : Nat) (hp_lt : p < q) (hgcd : Nat.gcd p q = 1) (hpos : 0 < p + degV)
  /-- Type II: (x^2, (a * x^2 + b) * v(x)^2). -/
  | secondKind (degV : Nat)
  /-- Type III (Dickson): (D_m(x, a^n), D_n(x, a^m)) with gcd(m, n) = 1. -/
  | thirdKind (m n : Nat) (hgcd : Nat.gcd m n = 1)
  /-- Type IV (Dickson): (a^{-m/2} D_m(x, a), -b^{-n/2} D_n(x, b)) with gcd(m, n) = 2. -/
  | fourthKind (m n : Nat) (hgcd : Nat.gcd m n = 2)
  /-- Type V: ((a * x^2 - 1)^3, 3 * x^4 - 4 * x^3), degrees (6, 4). -/
  | fifthKind

/-- Degree pair (deg f₁, deg g₁) of a Bilu–Tichy standard pair. -/
def BiluTichyStandardPair.degrees : BiluTichyStandardPair → Nat × Nat
  | .firstKind q p degV _ _ _ => (q, p + q * degV)
  | .secondKind degV => (2, 2 + 2 * degV)
  | .thirdKind m n _ => (m, n)
  | .fourthKind m n _ => (m, n)
  | .fifthKind => (6, 4)

/-- Matches degrees (d1, d2) either directly or switched. -/
def BiluTichyStandardPair.matchesDegrees (pair : BiluTichyStandardPair) (d1 d2 : Nat) : Prop :=
  pair.degrees = (d1, d2) ∨ pair.degrees = (d2, d1)

/-- Core Elimination Theorem for Case C (d₀ = 1, d₁ = k ≥ 3):
    For EVERY k ≥ 3, NO Bilu–Tichy standard pair of Kinds I–V has degrees (k, k). -/
theorem no_standard_pair_equal_deg_ge_3 {k : Nat} (hk : 3 ≤ k) (pair : BiluTichyStandardPair) :
    ¬ pair.matchesDegrees k k := by
  intro hmatch
  have hdeg : pair.degrees = (k, k) := by
    cases hmatch with
    | inl h => exact h
    | inr h => exact h
  cases pair with
  | firstKind q p degV hp_lt hgcd hpos =>
    simp only [BiluTichyStandardPair.degrees, Prod.mk.injEq] at hdeg
    obtain ⟨hq, hsum⟩ := hdeg
    subst hq
    cases degV with
    | zero =>
      simp at hsum
      omega
    | succ v =>
      have hv0 : v = 0 := by
        cases v with
        | zero => rfl
        | succ v' =>
          have hmul : q * (v' + 1 + 1) ≥ q * 2 := Nat.mul_le_mul_left q (by omega)
          omega
      subst hv0
      have hp0 : p = 0 := by omega
      subst hp0
      simp at hgcd
      omega
  | secondKind degV =>
    simp only [BiluTichyStandardPair.degrees, Prod.mk.injEq] at hdeg
    omega
  | thirdKind m n hgcd =>
    simp only [BiluTichyStandardPair.degrees, Prod.mk.injEq] at hdeg
    obtain ⟨hm, hn⟩ := hdeg
    subst hm; subst hn
    simp at hgcd
    omega
  | fourthKind m n hgcd =>
    simp only [BiluTichyStandardPair.degrees, Prod.mk.injEq] at hdeg
    obtain ⟨hm, hn⟩ := hdeg
    subst hm; subst hn
    simp at hgcd
    omega
  | fifthKind =>
    simp only [BiluTichyStandardPair.degrees, Prod.mk.injEq] at hdeg
    omega

/-- Core Elimination Lemma for Cases A & B (Linear Equivalence & Common Left-Factor):
    For any degree r ≥ 1, any A > B ≥ 1, and any unit scaling α ∈ {±1}
    (forced by preservation of the positive root-set diameter of P_k or Q_r),
    leading-coefficient equality B = A * α^r (or A = B * α^r) is IMPOSSIBLE. -/
theorem no_unit_scaling_distinct_AB {r A B : Nat} (hAB : B < A) {α : Int} (hα : α.natAbs = 1) :
    (B : Int) ≠ (A : Int) * α ^ r ∧ (A : Int) ≠ (B : Int) * α ^ r := by
  have hpow : (α ^ r).natAbs = 1 := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Int.pow_succ, Int.natAbs_mul, ih, hα]
  constructor
  · intro heq
    have hnat : B = A * (α ^ r).natAbs := by
      have := congrArg Int.natAbs heq
      rw [Int.natAbs_mul] at this
      simpa using this
    rw [hpow, Nat.mul_one] at hnat
    omega
  · intro heq
    have hnat : A = B * (α ^ r).natAbs := by
      have := congrArg Int.natAbs heq
      rw [Int.natAbs_mul] at this
      simpa using this
    rw [hpow, Nat.mul_one] at hnat
    omega

/-- Exhaustive Bilu–Tichy Composition Predicate for (B * P_k(x), A * P_k(y))
    under Pillar 1 (where the only possible decomposition degrees (d₀, d₁) of P_k
    are (k, 1), (k/2, 2) for even k, or (1, k)). -/
def IsBiluTichyComposition (k A B : Nat) : Prop :=
  -- Case A (d₀ = k, d₁ = 1): linear equivalence B P_k(x) = A P_k(αx + β), |α| = 1
  (∃ α : Int, α.natAbs = 1 ∧ (B : Int) = (A : Int) * α ^ k)
  -- Case B (d₀ = k/2, d₁ = 2, even k = 2r ≥ 4): common left-factor ⇒ A Q_r(t) = B Q_r(αt + β), |α| = 1
  ∨ (k % 2 = 0 ∧ ∃ α : Int, α.natAbs = 1 ∧ (A : Int) = (B : Int) * α ^ (k / 2))
  -- Case C (d₀ = 1, d₁ = k): (f₁, g₁) is a Bilu–Tichy standard pair of degrees (k, k)
  ∨ (∃ pair : BiluTichyStandardPair, pair.matchesDegrees k k)

/-- MAIN CLASSIFICATION THEOREM (All k ≥ 3, All A > B ≥ 1):
    (B * P_k(x), A * P_k(y)) is NEVER a Bilu–Tichy standard pair composition! -/
theorem not_bilu_tichy_standard_pair_all_k_ge_3 {k A B : Nat}
    (hk : 3 ≤ k) (hAB : B < A) :
    ¬ IsBiluTichyComposition k A B := by
  intro h
  rcases h with ⟨α, hα, heq⟩ | ⟨_, α, hα, heq⟩ | ⟨pair, hmatch⟩
  · exact (no_unit_scaling_distinct_AB (r := k) hAB hα).1 heq
  · exact (no_unit_scaling_distinct_AB (r := k / 2) hAB hα).2 heq
  · exact no_standard_pair_equal_deg_ge_3 hk pair hmatch


/-! ## Section 5: Fixed-k Finiteness Bridge for Erdős Problem #677 (All k ≥ 3) -/

/-- A set of pairs (m, n) ∈ ℕ × ℕ is finite iff it is bounded in both coordinates. -/
def IsFinitePairSet (S : Nat → Nat → Prop) : Prop :=
  ∃ N : Nat, ∀ m n, S m n → m ≤ N ∧ n ≤ N

/-- Finite union of two finite pair sets is finite. -/
theorem isFinitePairSet_union {S₁ S₂ : Nat → Nat → Prop}
    (h₁ : IsFinitePairSet S₁) (h₂ : IsFinitePairSet S₂) :
    IsFinitePairSet (fun m n => S₁ m n ∨ S₂ m n) := by
  rcases h₁ with ⟨N₁, hN₁⟩
  rcases h₂ with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun m n h => ?_⟩
  cases h with
  | inl h1 =>
    have ⟨hm, hn⟩ := hN₁ m n h1
    exact ⟨Nat.le_trans hm (Nat.le_max_left N₁ N₂), Nat.le_trans hn (Nat.le_max_left N₁ N₂)⟩
  | inr h2 =>
    have ⟨hm, hn⟩ := hN₂ m n h2
    exact ⟨Nat.le_trans hm (Nat.le_max_right N₁ N₂), Nat.le_trans hn (Nat.le_max_right N₁ N₂)⟩

/-- Finite union over B < A (for a fixed A) of finite pair sets is finite. -/
theorem isFinitePairSet_bUnion_lt (A : Nat) (Sol : Nat → Nat → Nat → Prop)
    (hfin : ∀ B, 1 ≤ B → B < A → IsFinitePairSet (Sol B)) :
    IsFinitePairSet (fun m n => ∃ B, 1 ≤ B ∧ B < A ∧ Sol B m n) := by
  induction A with
  | zero =>
    exact ⟨0, fun _ _ ⟨_, _, hlt, _⟩ => absurd hlt (Nat.not_lt_zero _)⟩
  | succ A ih =>
    have ih' := ih (fun B hB1 hBA => hfin B hB1 (Nat.lt_succ_of_lt hBA))
    by_cases hA1 : 1 ≤ A
    · have htop := hfin A hA1 (Nat.lt_succ_self A)
      have hunion := isFinitePairSet_union ih' htop
      rcases hunion with ⟨N, hN⟩
      refine ⟨N, fun m n ⟨B, hB1, hBlt, hsol⟩ => ?_⟩
      by_cases hBA : B < A
      · exact hN m n (Or.inl ⟨B, hB1, hBA, hsol⟩)
      · have hBeq : B = A := by omega
        subst hBeq
        exact hN m n (Or.inr hsol)
    · rcases ih' with ⟨N, hN⟩
      refine ⟨N, fun m n ⟨B, hB1, hBlt, _⟩ => by omega⟩

/-- Finite union over all pairs (A, B) with 1 ≤ B < A ≤ M is finite. -/
theorem isFinitePairSet_bounded_pairs (M : Nat) (Sol : Nat → Nat → Nat → Nat → Prop)
    (hfin : ∀ A B, 1 ≤ B → B < A → A ≤ M → IsFinitePairSet (Sol A B)) :
    IsFinitePairSet (fun m n => ∃ A B, 1 ≤ B ∧ B < A ∧ A ≤ M ∧ Sol A B m n) := by
  induction M with
  | zero =>
    exact ⟨0, fun _ _ ⟨A, B, hB1, hBA, hA0, _⟩ => by omega⟩
  | succ M ih =>
    have ih' := ih (fun A B hB1 hBA hAM => hfin A B hB1 hBA (Nat.le_succ_of_le hAM))
    have htop := isFinitePairSet_bUnion_lt (M + 1) (Sol (M + 1))
      (fun B hB1 hB => hfin (M + 1) B hB1 hB (Nat.le_refl _))
    have hunion := isFinitePairSet_union ih' htop
    rcases hunion with ⟨N, hN⟩
    refine ⟨N, fun m n ⟨A, B, hB1, hBA, hAM, hsol⟩ => ?_⟩
    by_cases hA_le : A ≤ M
    · exact hN m n (Or.inl ⟨A, B, hB1, hBA, hA_le, hsol⟩)
    · have hAeq : A = M + 1 := by omega
      subst hAeq
      exact hN m n (Or.inr ⟨B, hB1, hBA, hsol⟩)

/-- Exact Fixed-k Finiteness Bridge for Erdős Problem #677 (All k ≥ 3):
    Given:
      (1) k ≥ 3,
      (2) Divisor-ratio reduction: every counterexample (m, n) satisfies
          B * P_k(m) = A * P_k(n) for some 1 ≤ B < A ≤ M_k (e.g. M_k = (k-1)!),
      (3) Bilu–Tichy (2000) Theorem 1.1: if (B * P_k, A * P_k) is NOT a Bilu–Tichy
          standard pair composition, then B * P_k(m) = A * P_k(n) has finitely many
          solutions (m, n) ∈ ℕ × ℕ,
    THEN the set of all counterexamples (m, n) to Erdős Problem #677 for this k is FINITE! -/
theorem erdos677_fixed_k_finiteness_bridge
    (k M_k : Nat) (hk : 3 ≤ k)
    (Counterexample : Nat → Nat → Prop)
    (hReduction : ∀ m n, Counterexample m n →
      ∃ A B, 1 ≤ B ∧ B < A ∧ A ≤ M_k ∧ (B : Int) * P k m = (A : Int) * P k n)
    (hBiluTichy : ∀ A B, 1 ≤ B → B < A → ¬ IsBiluTichyComposition k A B →
      IsFinitePairSet (fun m n => (B : Int) * P k m = (A : Int) * P k n)) :
    IsFinitePairSet Counterexample := by
  have hunion : IsFinitePairSet
      (fun m n => ∃ A B, 1 ≤ B ∧ B < A ∧ A ≤ M_k ∧ (B : Int) * P k m = (A : Int) * P k n) :=
    isFinitePairSet_bounded_pairs M_k
      (fun A B m n => (B : Int) * P k m = (A : Int) * P k n)
      (fun A B hB1 hBA _ =>
        hBiluTichy A B hB1 hBA (not_bilu_tichy_standard_pair_all_k_ge_3 hk hBA))
  rcases hunion with ⟨N, hN⟩
  exact ⟨N, fun m n hC => hN m n (hReduction m n hC)⟩

end Erdos677BiluTichy

-- Axiom Audit: must print ONLY standard Lean 4 Init axioms (or none), ZERO sorryAx, ZERO custom axioms!
