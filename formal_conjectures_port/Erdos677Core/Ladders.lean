import Erdos677Core.Basic

namespace Erdos677Core

/-!
# Prime Ladders and Finite Verification Certificates (Pure Kernel `decide`)
-/

def checkLadder (step : Nat) : List Nat → Bool
  | [] => false
  | [p] => isPrimeBool p
  | p :: q :: rest =>
    isPrimeBool p && decide (p < q) && decide (q - p ≤ step) && checkLadder step (q :: rest)

def listLast : List Nat → Nat
  | [] => 0
  | [p] => p
  | _ :: rest => listLast rest

theorem exists_prime_of_checkLadder {step n k : Nat} {xs : List Nat}
    (hstep1 : 1 ≤ step) (hstep : step ≤ k) (hchk : checkLadder step xs = true) :
    ∀ a rest, xs = a :: rest → a ≤ n → n + step ≤ listLast xs →
    ∃ p, IsPrime p ∧ n < p ∧ p ≤ n + k := by
  induction xs with
  | nil => intro _ _ h; cases h
  | cons x tl ih =>
    intro a rest heq han hlast
    cases heq
    cases tl with
    | nil =>
      simp [listLast] at hlast
      omega
    | cons y rest2 =>
      simp only [checkLadder, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hpy : IsPrime y := by
        cases rest2 with
        | nil => exact (isPrimeBool_iff y).mp hchk.2
        | cons z rest3 =>
          simp only [checkLadder, Bool.and_eq_true] at hchk
          exact (isPrimeBool_iff y).mp hchk.2.1.1.1
      by_cases hny : n < y
      · exact ⟨y, hpy, hny, by omega⟩
      · have hyn : y ≤ n := Nat.le_of_not_lt hny
        have hlast' : n + step ≤ listLast (y :: rest2) := hlast
        exact ih hchk.2 y rest2 rfl hyn hlast'

private def prime_in_block_step120_c0 : List Nat := [2, 113, 233, 353, 467, 587, 701, 821, 941, 1061, 1181, 1301, 1409, 1523, 1637, 1753, 1873, 1993, 2113, 2221, 2341, 2459, 2579, 2699, 2819, 2939, 3049, 3169, 3271, 3391, 3511, 3631, 3739, 3853, 3967, 4079]
private theorem prime_in_block_step120_ok0 : checkLadder 120 prime_in_block_step120_c0 = true := by decide
private def prime_in_block_step120_c1 : List Nat := [3853, 3967, 4079, 4177, 4297, 4409, 4523, 4643, 4759, 4877, 4993, 5113, 5233, 5351, 5471, 5591, 5711, 5827, 5939, 6053, 6173, 6287, 6397, 6491, 6607, 6719, 6833, 6949, 7069, 7187, 7307, 7417, 7537, 7649, 7759, 7879]
private theorem prime_in_block_step120_ok1 : checkLadder 120 prime_in_block_step120_c1 = true := by decide
private def prime_in_block_step120_c2 : List Nat := [7759, 7879, 7993, 8111, 8231, 8329, 8447, 8563, 8681, 8783, 8893, 9013, 9133, 9241, 9349, 9467, 9587, 9697, 9817, 9931, 10039, 10159, 10273, 10391, 10501, 10613, 10733, 10853, 10973, 11093, 11213, 11329, 11447, 11551, 11657, 11777]
private theorem prime_in_block_step120_ok2 : checkLadder 120 prime_in_block_step120_c2 = true := by decide
private def prime_in_block_step120_c3 : List Nat := [11657, 11777, 11897, 12011, 12119, 12239, 12347, 12457, 12577, 12697, 12809, 12923, 13043, 13163, 13267, 13381, 13499, 13619, 13729, 13841, 13933, 14051, 14159, 14251, 14369, 14489, 14593, 14713, 14831, 14951, 15061, 15173, 15289, 15401, 15511, 15629]
private theorem prime_in_block_step120_ok3 : checkLadder 120 prime_in_block_step120_c3 = true := by decide
private def prime_in_block_step120_c4 : List Nat := [15401, 15511, 15629, 15749, 15859, 15973, 16091, 16193, 16301, 16421, 16529, 16649, 16763, 16883, 16993, 17107, 17167]
private theorem prime_in_block_step120_ok4 : checkLadder 120 prime_in_block_step120_c4 = true := by decide

theorem prime_in_block_step120 {n k : Nat} (hk : 120 ≤ k) (hn1 : 2 ≤ n) (hn2 : n + 120 ≤ 17167) :
    ∃ p, IsPrime p ∧ n < p ∧ p ≤ n + k := by
  by_cases h0 : n + 120 ≤ 4079
  · exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step120_ok0 2 _ rfl (by omega) h0
  by_cases h1 : n + 120 ≤ 7879
  · exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step120_ok1 3853 _ rfl (by omega) h1
  by_cases h2 : n + 120 ≤ 11777
  · exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step120_ok2 7759 _ rfl (by omega) h2
  by_cases h3 : n + 120 ≤ 15629
  · exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step120_ok3 11657 _ rfl (by omega) h3
  exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step120_ok4 15401 _ rfl (by omega) hn2

private def prime_in_block_step44_c0 : List Nat := [2, 43, 83, 127, 167, 211, 251, 293, 337, 379, 421, 463, 503, 547, 587, 631, 673, 709, 751, 787, 829, 863, 907, 947, 991, 1033, 1069, 1109, 1153, 1193, 1237, 1279, 1321, 1361, 1399, 1439]
private theorem prime_in_block_step44_ok0 : checkLadder 44 prime_in_block_step44_c0 = true := by decide
private def prime_in_block_step44_c1 : List Nat := [1361, 1399, 1439, 1483, 1523, 1567, 1609, 1637, 1669, 1709, 1753, 1789, 1831, 1873, 1913, 1951, 1993, 2029, 2069, 2113, 2153, 2179, 2221, 2251, 2293, 2333, 2377, 2417, 2459, 2503, 2543, 2579, 2621, 2663, 2707, 2749]
private theorem prime_in_block_step44_ok1 : checkLadder 44 prime_in_block_step44_c1 = true := by decide
private def prime_in_block_step44_c2 : List Nat := [2663, 2707, 2749, 2791, 2833, 2861, 2903, 2939, 2971, 3011, 3049, 3089, 3121, 3163, 3203, 3229, 3271, 3313, 3347, 3391, 3433, 3469, 3511, 3547, 3583, 3623, 3659, 3701, 3739, 3779, 3823, 3863, 3907, 3947, 3989, 4027]
private theorem prime_in_block_step44_ok2 : checkLadder 44 prime_in_block_step44_c2 = true := by decide
private def prime_in_block_step44_c3 : List Nat := [3947, 3989, 4027, 4057, 4099, 4139, 4177, 4219, 4261, 4297, 4339, 4373, 4409, 4451, 4493, 4523, 4567, 4603, 4643, 4679, 4723, 4759, 4801, 4831, 4871, 4909, 4951, 4993, 5023, 5059, 5101, 5119, 5153, 5197, 5237, 5281]
private theorem prime_in_block_step44_ok3 : checkLadder 44 prime_in_block_step44_c3 = true := by decide
private def prime_in_block_step44_c4 : List Nat := [5237, 5281, 5323, 5351, 5393, 5437, 5479, 5521, 5563, 5591, 5623, 5659, 5701, 5743, 5783, 5827, 5869, 5903, 5939, 5981, 6011, 6053, 6091, 6133, 6173, 6217, 6257, 6301, 6343, 6379, 6421, 6451, 6491, 6529, 6571, 6607]
private theorem prime_in_block_step44_ok4 : checkLadder 44 prime_in_block_step44_c4 = true := by decide
private def prime_in_block_step44_c5 : List Nat := [6529, 6571, 6607, 6637, 6679, 6719, 6763, 6803, 6841, 6883, 6917, 6961, 7001, 7043, 7079, 7121, 7159, 7193, 7237, 7253, 7297, 7333, 7369, 7411, 7451, 7489, 7529, 7573, 7607, 7649, 7691, 7727, 7759, 7793, 7829, 7873]
private theorem prime_in_block_step44_ok5 : checkLadder 44 prime_in_block_step44_c5 = true := by decide
private def prime_in_block_step44_c6 : List Nat := [7829, 7873, 7907, 7951, 7993, 8017, 8059, 8101, 8123, 8167, 8209, 8243, 8287, 8329, 8369, 8389, 8431, 8467, 8501, 8543, 8581, 8623, 8663, 8707, 8747, 8783, 8821, 8863, 8893, 8933, 8971, 9013, 9049, 9091, 9133, 9173]
private theorem prime_in_block_step44_ok6 : checkLadder 44 prime_in_block_step44_c6 = true := by decide
private def prime_in_block_step44_c7 : List Nat := [9091, 9133, 9173, 9209, 9241, 9283, 9323, 9349, 9391, 9433, 9473, 9511, 9551, 9587, 9631, 9661, 9697, 9739, 9781, 9817, 9859, 9901, 9941, 9973, 10009, 10039, 10079, 10111, 10151, 10193, 10223, 10267, 10303, 10343, 10369, 10399]
private theorem prime_in_block_step44_ok7 : checkLadder 44 prime_in_block_step44_c7 = true := by decide
private def prime_in_block_step44_c8 : List Nat := [10343, 10369, 10399, 10433, 10477, 10513, 10531, 10567, 10607, 10651, 10691, 10733, 10771, 10799, 10837, 10867, 10909, 10949, 10993, 11027, 11071, 11113, 11149, 11177, 11213, 11257, 11299, 11329, 11369, 11411, 11447, 11491, 11527, 11551, 11593, 11633]
private theorem prime_in_block_step44_ok8 : checkLadder 44 prime_in_block_step44_c8 = true := by decide
private def prime_in_block_step44_c9 : List Nat := [11551, 11593, 11633, 11677, 11719, 11743, 11783, 11827, 11867, 11909, 11953, 11987, 12011, 12049, 12073, 12113, 12157, 12197, 12241, 12281, 12323, 12347, 12391, 12433, 12473, 12517, 12553, 12589, 12619, 12659, 12703, 12743, 12781, 12823, 12853, 12893]
private theorem prime_in_block_step44_ok9 : checkLadder 44 prime_in_block_step44_c9 = true := by decide
private def prime_in_block_step44_c10 : List Nat := [12823, 12853, 12893, 12923, 12967, 13009, 13049, 13093, 13127, 13171, 13187, 13229, 13267, 13309, 13339, 13381, 13421, 13463, 13499, 13537, 13577, 13619, 13649, 13693, 13729, 13763, 13807, 13841, 13883, 13921, 13963, 13999, 14033, 14071, 14107, 14149]
private theorem prime_in_block_step44_ok10 : checkLadder 44 prime_in_block_step44_c10 = true := by decide
private def prime_in_block_step44_c11 : List Nat := [14071, 14107, 14149, 14177, 14221, 14251, 14293, 14327, 14369, 14401]
private theorem prime_in_block_step44_ok11 : checkLadder 44 prime_in_block_step44_c11 = true := by decide

theorem prime_in_block_step44 {n k : Nat} (hk : 44 ≤ k) (hn1 : 2 ≤ n) (hn2 : n + 44 ≤ 14401) :
    ∃ p, IsPrime p ∧ n < p ∧ p ≤ n + k := by
  by_cases h0 : n + 44 ≤ 1439
  · exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step44_ok0 2 _ rfl (by omega) h0
  by_cases h1 : n + 44 ≤ 2749
  · exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step44_ok1 1361 _ rfl (by omega) h1
  by_cases h2 : n + 44 ≤ 4027
  · exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step44_ok2 2663 _ rfl (by omega) h2
  by_cases h3 : n + 44 ≤ 5281
  · exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step44_ok3 3947 _ rfl (by omega) h3
  by_cases h4 : n + 44 ≤ 6607
  · exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step44_ok4 5237 _ rfl (by omega) h4
  by_cases h5 : n + 44 ≤ 7873
  · exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step44_ok5 6529 _ rfl (by omega) h5
  by_cases h6 : n + 44 ≤ 9173
  · exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step44_ok6 7829 _ rfl (by omega) h6
  by_cases h7 : n + 44 ≤ 10399
  · exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step44_ok7 9091 _ rfl (by omega) h7
  by_cases h8 : n + 44 ≤ 11633
  · exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step44_ok8 10343 _ rfl (by omega) h8
  by_cases h9 : n + 44 ≤ 12893
  · exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step44_ok9 11551 _ rfl (by omega) h9
  by_cases h10 : n + 44 ≤ 14149
  · exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step44_ok10 12823 _ rfl (by omega) h10
  exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step44_ok11 14071 _ rfl (by omega) hn2

private def prime_in_block_step14_c0 : List Nat := [2, 13, 23, 37, 47, 61, 73, 83, 97, 109, 113, 127, 139, 151, 163, 173, 181, 193, 199, 211, 223, 233, 241, 251, 263, 271]
private theorem prime_in_block_step14_ok0 : checkLadder 14 prime_in_block_step14_c0 = true := by decide

theorem prime_in_block_step14 {n k : Nat} (hk : 14 ≤ k) (hn1 : 2 ≤ n) (hn2 : n + 14 ≤ 271) :
    ∃ p, IsPrime p ∧ n < p ∧ p ≤ n + k := by
  exact exists_prime_of_checkLadder (by decide) hk prime_in_block_step14_ok0 2 _ rfl (by omega) hn2

/-- Linear-time verified checker that `4 * pi k ≤ k` for `120 ≤ k` in a chunk. -/
def checkFourPiChunk (cur piCur : Nat) : Nat → Nat × Bool
  | 0 => (piCur, true)
  | fuel + 1 =>
    let next := cur + 1
    let piNext := piCur + (if isPrimeBool next then 1 else 0)
    let ok := if 120 ≤ next then decide (4 * piNext ≤ next) else true
    let (piEnd, restOk) := checkFourPiChunk next piNext fuel
    (piEnd, ok && restOk)

private theorem checkFourPiChunk_sound (cur piCur fuel piEnd : Nat)
    (hpi : pi cur = piCur) (hchk : checkFourPiChunk cur piCur fuel = (piEnd, true)) :
    pi (cur + fuel) = piEnd ∧
    ∀ k, cur < k → k ≤ cur + fuel → 120 ≤ k → 4 * pi k ≤ k := by
  induction fuel generalizing cur piCur with
  | zero =>
    simp only [checkFourPiChunk, Prod.mk.injEq] at hchk
    exact ⟨by simpa [hchk.1] using hpi, fun k hk1 hk2 => by omega⟩
  | succ f ih =>
    simp only [checkFourPiChunk] at hchk
    let piNext := piCur + (if isPrimeBool (cur + 1) = true then 1 else 0)
    have hpi_next : pi (cur + 1) = piNext := by simp [pi, hpi, piNext]
    cases hrec : checkFourPiChunk (cur + 1) piNext f with
    | mk pE bE =>
      rw [hrec] at hchk
      simp only [Prod.mk.injEq, Bool.and_eq_true] at hchk
      have hpE := hchk.1
      have hok1 := hchk.2.1
      have hok2 := hchk.2.2
      subst hpE; subst hok2
      have ⟨hpi_end, hall⟩ := ih (cur + 1) piNext hpi_next hrec
      refine ⟨by rwa [show cur + 1 + f = cur + (f + 1) by omega] at hpi_end, ?_⟩
      intro k hk1 hk2 hk120
      by_cases hkeq : k = cur + 1
      · subst hkeq
        rw [hpi_next]
        rw [if_pos hk120, decide_eq_true_eq] at hok1
        exact hok1
      · exact hall k (by omega) (by omega) hk120

private theorem fourPi_c0 : checkFourPiChunk 0 0 100 = (25, true) := by decide
private theorem fourPi_c1 : checkFourPiChunk 100 25 100 = (46, true) := by decide
private theorem fourPi_c2 : checkFourPiChunk 200 46 100 = (62, true) := by decide
private theorem fourPi_c3 : checkFourPiChunk 300 62 100 = (78, true) := by decide
private theorem fourPi_c4 : checkFourPiChunk 400 78 100 = (95, true) := by decide
private theorem fourPi_c5 : checkFourPiChunk 500 95 100 = (109, true) := by decide
private theorem fourPi_c6 : checkFourPiChunk 600 109 100 = (125, true) := by decide
private theorem fourPi_c7 : checkFourPiChunk 700 125 100 = (139, true) := by decide
private theorem fourPi_c8 : checkFourPiChunk 800 139 100 = (154, true) := by decide
private theorem fourPi_c9 : checkFourPiChunk 900 154 100 = (168, true) := by decide
private theorem fourPi_c10 : checkFourPiChunk 1000 168 100 = (184, true) := by decide
private theorem fourPi_c11 : checkFourPiChunk 1100 184 100 = (196, true) := by decide
private theorem fourPi_c12 : checkFourPiChunk 1200 196 100 = (211, true) := by decide
private theorem fourPi_c13 : checkFourPiChunk 1300 211 100 = (222, true) := by decide
private theorem fourPi_c14 : checkFourPiChunk 1400 222 100 = (239, true) := by decide

theorem four_mul_pi_le_of_range {k : Nat} (hk1 : 120 ≤ k) (hk2 : k < 1500) : 4 * pi k ≤ k := by
  have hp0 : pi 0 = 0 := rfl
  have ⟨hp1, hall0⟩ := checkFourPiChunk_sound 0 0 100 25 hp0 fourPi_c0
  have ⟨hp2, hall1⟩ := checkFourPiChunk_sound 100 25 100 46 hp1 fourPi_c1
  have ⟨hp3, hall2⟩ := checkFourPiChunk_sound 200 46 100 62 hp2 fourPi_c2
  have ⟨hp4, hall3⟩ := checkFourPiChunk_sound 300 62 100 78 hp3 fourPi_c3
  have ⟨hp5, hall4⟩ := checkFourPiChunk_sound 400 78 100 95 hp4 fourPi_c4
  have ⟨hp6, hall5⟩ := checkFourPiChunk_sound 500 95 100 109 hp5 fourPi_c5
  have ⟨hp7, hall6⟩ := checkFourPiChunk_sound 600 109 100 125 hp6 fourPi_c6
  have ⟨hp8, hall7⟩ := checkFourPiChunk_sound 700 125 100 139 hp7 fourPi_c7
  have ⟨hp9, hall8⟩ := checkFourPiChunk_sound 800 139 100 154 hp8 fourPi_c8
  have ⟨hp10, hall9⟩ := checkFourPiChunk_sound 900 154 100 168 hp9 fourPi_c9
  have ⟨hp11, hall10⟩ := checkFourPiChunk_sound 1000 168 100 184 hp10 fourPi_c10
  have ⟨hp12, hall11⟩ := checkFourPiChunk_sound 1100 184 100 196 hp11 fourPi_c11
  have ⟨hp13, hall12⟩ := checkFourPiChunk_sound 1200 196 100 211 hp12 fourPi_c12
  have ⟨hp14, hall13⟩ := checkFourPiChunk_sound 1300 211 100 222 hp13 fourPi_c13
  have ⟨hp15, hall14⟩ := checkFourPiChunk_sound 1400 222 100 239 hp14 fourPi_c14
  by_cases h0 : k ≤ 100
  · exact hall0 k (by omega) h0 hk1
  by_cases h1 : k ≤ 200
  · exact hall1 k (by omega) h1 hk1
  by_cases h2 : k ≤ 300
  · exact hall2 k (by omega) h2 hk1
  by_cases h3 : k ≤ 400
  · exact hall3 k (by omega) h3 hk1
  by_cases h4 : k ≤ 500
  · exact hall4 k (by omega) h4 hk1
  by_cases h5 : k ≤ 600
  · exact hall5 k (by omega) h5 hk1
  by_cases h6 : k ≤ 700
  · exact hall6 k (by omega) h6 hk1
  by_cases h7 : k ≤ 800
  · exact hall7 k (by omega) h7 hk1
  by_cases h8 : k ≤ 900
  · exact hall8 k (by omega) h8 hk1
  by_cases h9 : k ≤ 1000
  · exact hall9 k (by omega) h9 hk1
  by_cases h10 : k ≤ 1100
  · exact hall10 k (by omega) h10 hk1
  by_cases h11 : k ≤ 1200
  · exact hall11 k (by omega) h11 hk1
  by_cases h12 : k ≤ 1300
  · exact hall12 k (by omega) h12 hk1
  by_cases h13 : k ≤ 1400
  · exact hall13 k (by omega) h13 hk1
  exact hall14 k (by omega) (by omega) hk1

/-- Checker that `M ^ (k - pi k) > k ^ k` for `lo ≤ k < hi`. -/
def checkSmallBoundAux (M lo hi cur piCur : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    let next := cur + 1
    let piNext := piCur + (if isPrimeBool next then 1 else 0)
    (if lo ≤ next ∧ next < hi then decide (next ^ next < M ^ (next - piNext)) else true) &&
      checkSmallBoundAux M lo hi next piNext fuel

private theorem checkSmallBoundAux_sound (M lo hi cur piCur fuel : Nat)
    (hpi : pi cur = piCur) (hchk : checkSmallBoundAux M lo hi cur piCur fuel = true) :
    ∀ k, cur < k → k ≤ cur + fuel → lo ≤ k → k < hi → k ^ k < M ^ (k - pi k) := by
  induction fuel generalizing cur piCur with
  | zero => intro k hk1 hk2; omega
  | succ f ih =>
    intro k hk1 hk2 hlo hhi
    simp only [checkSmallBoundAux, Bool.and_eq_true] at hchk
    have hpi_next : pi (cur + 1) = piCur + (if isPrimeBool (cur + 1) = true then 1 else 0) := by
      simp [pi, hpi]
    by_cases hkeq : k = cur + 1
    · subst hkeq
      rw [hpi_next]
      have h1 := hchk.1
      rw [if_pos ⟨hlo, hhi⟩, decide_eq_true_eq] at h1
      exact h1
    · exact ih (cur + 1) _ hpi_next hchk.2 k (by omega) (by omega) hlo hhi

theorem small_bound_14_44 {k : Nat} (hk1 : 14 ≤ k) (hk2 : k < 44) :
    k ^ k < 265 ^ (k - pi k) := by
  have hchk : checkSmallBoundAux 265 14 44 0 0 44 = true := by decide
  exact checkSmallBoundAux_sound 265 14 44 0 0 44 rfl hchk k (by omega) (by omega) hk1 hk2

theorem small_bound_1_14 {k : Nat} (hk1 : 1 ≤ k) (hk2 : k < 14) :
    k ^ k < 118 ^ (k - pi k) := by
  have hchk : checkSmallBoundAux 118 1 14 0 0 14 = true := by decide
  exact checkSmallBoundAux_sound 118 1 14 0 0 14 rfl hchk k (by omega) (by omega) hk1 hk2

/-- Direct kernel-verified Sylvester-Schur checker for `1 ≤ k < 14` and `k ≤ n`, `n + k < 118`. -/
def hasPrimeGtDvd (k x : Nat) : Nat → Bool
  | 0 => false
  | p + 1 =>
    if k < p + 1 && isPrimeBool (p + 1) && decide (x % (p + 1) = 0) then true
    else hasPrimeGtDvd k x p

private theorem hasPrimeGtDvd_sound {k x B : Nat} (h : hasPrimeGtDvd k x B = true) :
    ∃ p, IsPrime p ∧ k < p ∧ p ∣ x := by
  induction B with
  | zero => simp [hasPrimeGtDvd] at h
  | succ p ih =>
    simp only [hasPrimeGtDvd] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨p + 1, (isPrimeBool_iff (p + 1)).mp hc.1.2, hc.1.1, Nat.dvd_of_mod_eq_zero hc.2⟩
    · exact ih h

def blockHasPrimeGt (k n : Nat) : Nat → Bool
  | 0 => false
  | i + 1 => hasPrimeGtDvd k (n + i + 1) (n + i + 1) || blockHasPrimeGt k n i

private theorem blockHasPrimeGt_sound {k n t : Nat} (ht : t ≤ k)
    (h : blockHasPrimeGt k n t = true) :
    ∃ p, IsPrime p ∧ k < p ∧ p ∣ L k n := by
  induction t with
  | zero => simp [blockHasPrimeGt] at h
  | succ t ih =>
    simp only [blockHasPrimeGt, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rcases hasPrimeGtDvd_sound h1 with ⟨p, hp, hkp, hpd⟩
      refine ⟨p, hp, hkp, (prime_dvd_L_iff hp).mpr ⟨t + 1, by omega, ht, ?_⟩⟩
      rwa [← Nat.add_assoc]
    · exact ih (by omega) h2

def checkTinyRange (k : Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
    (if k ≤ n + 1 ∧ n + 1 + k < 118 then blockHasPrimeGt k (n + 1) k else true) &&
      checkTinyRange k n

private theorem checkTinyRange_sound {k B : Nat} (h : checkTinyRange k B = true) :
    ∀ n, 1 ≤ n → n ≤ B → k ≤ n → n + k < 118 → ∃ p, IsPrime p ∧ k < p ∧ p ∣ L k n := by
  induction B with
  | zero => intro n hn1 hn0; omega
  | succ B ih =>
    intro n hn1 hnB hkn hnk
    simp only [checkTinyRange, Bool.and_eq_true] at h
    by_cases heq : n = B + 1
    · subst heq
      have h1 := h.1
      rw [if_pos ⟨hkn, hnk⟩] at h1
      exact blockHasPrimeGt_sound (Nat.le_refl k) h1
    · exact ih h.2 n hn1 (by omega) hkn hnk

def checkAllTiny : Nat → Bool
  | 0 => true
  | k + 1 => checkTinyRange (k + 1) 118 && checkAllTiny k

private theorem checkAllTiny_sound {K : Nat} (h : checkAllTiny K = true) :
    ∀ k, 1 ≤ k → k ≤ K → ∀ n, k ≤ n → n + k < 118 →
    ∃ p, IsPrime p ∧ k < p ∧ p ∣ L k n := by
  induction K with
  | zero => intro k hk1 hk0; omega
  | succ K ih =>
    intro k hk1 hkK n hkn hnk
    simp only [checkAllTiny, Bool.and_eq_true] at h
    by_cases heq : k = K + 1
    · subst heq
      exact checkTinyRange_sound h.1 n (by omega) (by omega) hkn hnk
    · exact ih h.2 k hk1 (by omega) n hkn hnk

theorem sylvester_schur_tiny {k n : Nat} (hk1 : 1 ≤ k) (hk14 : k < 14)
    (hkn : k ≤ n) (hnk : n + k < 118) :
    ∃ p, IsPrime p ∧ k < p ∧ p ∣ L k n := by
  have hchk : checkAllTiny 13 = true := by decide
  exact checkAllTiny_sound hchk k hk1 (by omega) n hkn hnk

end Erdos677Core
