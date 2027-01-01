import RankThreeEndpoint.Defs
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.SplitIfs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Fin

/-!
# RankThreeEndpoint.IntervalCert27

Self-contained kernel-checked certificate file for the rank-three endpoint route.

Part A: the exact 27-cell rational interval certificate for the selected-wedge
cross-cost bracket.  Each cell i covers the band d in [i/200, (i+1)/200]; on
that band the bracket lower bound C(g,h,delta) = 2 (g-h)^2 - 2 delta g + delta^2/4
is shown to exceed the budget envelope M0(d) = d (1 - 7 d) / 4 at the exact
cell endpoints, with minimal gap 9622593 / 6400000000 > 0.

Part B: the two exact scaled 3 x 3 LDL factorizations of the Yu
negative-column quadratic forms, whose diagonal entries are exactly the six
scaled pivot values recorded by the independent audit, all strictly positive.

All numeric data are exact rationals or exact rational-plus-sqrt(3) values.
-/

namespace RankThreeEndpoint

noncomputable section

/-- Cross-cost lower bracket in the real analytic form. -/
def crossPenalty (g h d : ℝ) : ℝ := 2 * (g - h) ^ 2 - 2 * d * g + d ^ 2 / 4

/-- Exact rational version of the cross-cost lower bracket. -/
def crossPenaltyRat (g h d : ℚ) : ℚ := 2 * (g - h) ^ 2 - 2 * d * g + d ^ 2 / 4

/-- Budget envelope d (1 - 7 d) / 4 in the real analytic form. -/
def mBound (d : ℝ) : ℝ := d * (1 - 7 * d) / 4

/-- Exact rational version of the budget envelope. -/
def mBoundRat (d : ℚ) : ℚ := d * (1 - 7 * d) / 4

/-- Quadratic form of a 3 x 3 real matrix. -/
def qform3 (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * v i * v j

/-! ## Part B: exact scaled LDL data -/

/-- Scaled matrix for the first negative-column case G = {{2,1,0},{1,1,0},{0,0,0}}. -/
def yuScaledA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![14 / 3, -19 / 3 + 2 * Real.sqrt 3, -16 / 3 + 2 * Real.sqrt 3;
     -19 / 3 + 2 * Real.sqrt 3, 17 / 3, -16 / 3 + 2 * Real.sqrt 3;
     -16 / 3 + 2 * Real.sqrt 3, -16 / 3 + 2 * Real.sqrt 3, 20 / 3]

/-- Scaled matrix for the second negative-column case G = diag(3,0,0). -/
def yuScaledB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![11 / 3, -16 / 3 + 2 * Real.sqrt 3, -16 / 3 + 2 * Real.sqrt 3;
     -16 / 3 + 2 * Real.sqrt 3, 20 / 3, -16 / 3 + 2 * Real.sqrt 3;
     -16 / 3 + 2 * Real.sqrt 3, -16 / 3 + 2 * Real.sqrt 3, 20 / 3]

/-- First LDL pivot of the first scaled matrix. -/
def yA1 : ℝ := 14 / 3

/-- Second multiplier of the first scaled LDL. -/
def yL21A : ℝ := -19 / 14 + 3 * Real.sqrt 3 / 7

/-- Third multiplier of the first scaled LDL. -/
def yL31A : ℝ := -8 / 7 + 3 * Real.sqrt 3 / 7

/-- Second LDL pivot of the first scaled matrix. -/
def yA2 : ℝ := -11 / 2 + 38 * Real.sqrt 3 / 7

/-- Second-row multiplier of the first scaled LDL. -/
def yL32A : ℝ := 6020 / 11399 - 8566 * Real.sqrt 3 / 11399

/-- Third LDL pivot of the first scaled matrix. -/
def yA3 : ℝ := 248248 / 11399 - 119744 * Real.sqrt 3 / 11399

/-- First LDL pivot of the second scaled matrix. -/
def yB1 : ℝ := 11 / 3

/-- Second multiplier of the second scaled LDL. -/
def yL21B : ℝ := -16 / 11 + 6 * Real.sqrt 3 / 11

/-- Third multiplier of the second scaled LDL. -/
def yL31B : ℝ := -16 / 11 + 6 * Real.sqrt 3 / 11

/-- Second LDL pivot of the second scaled matrix. -/
def yB2 : ℝ := -48 / 11 + 64 * Real.sqrt 3 / 11

/-- Second-row multiplier of the second scaled LDL. -/
def yL32B : ℝ := 41 / 52 - 77 * Real.sqrt 3 / 104

/-- Third LDL pivot of the second scaled matrix. -/
def yB3 : ℝ := 1347 / 52 - 162 * Real.sqrt 3 / 13

/-- Square of the radical, used as a rewrite fact. -/
theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := by norm_num

/-- Cube of the radical. -/
theorem sqrt3_cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  rw [pow_succ, sqrt3_sq]

/-- Exact LDL identity for the first scaled Yu matrix. -/
theorem yuScaledA_ldl (v : Fin 3 → ℝ) :
    qform3 yuScaledA v
      = yA1 * (v 0 + yL21A * v 1 + yL31A * v 2) ^ 2
        + yA2 * (v 1 + yL32A * v 2) ^ 2 + yA3 * (v 2) ^ 2 := by
  simp [qform3, yuScaledA, yA1, yA2, yA3, yL21A, yL31A, yL32A, Fin.sum_univ_three]
  ring_nf
  rw [sqrt3_cube, sqrt3_sq]
  ring

/-- Exact LDL identity for the second scaled Yu matrix. -/
theorem yuScaledB_ldl (v : Fin 3 → ℝ) :
    qform3 yuScaledB v
      = yB1 * (v 0 + yL21B * v 1 + yL31B * v 2) ^ 2
        + yB2 * (v 1 + yL32B * v 2) ^ 2 + yB3 * (v 2) ^ 2 := by
  simp [qform3, yuScaledB, yB1, yB2, yB3, yL21B, yL31B, yL32B, Fin.sum_univ_three]
  ring_nf
  rw [sqrt3_cube, sqrt3_sq]
  ring

/-! ## Part B: strict positivity of the scaled pivots -/

theorem yA1_pos : 0 < yA1 := by
  rw [yA1]; norm_num

theorem yB1_pos : 0 < yB1 := by
  rw [yB1]; norm_num

theorem yA2_pos : 0 < yA2 := by
  rw [yA2]
  have hsq : (76 * Real.sqrt 3) ^ 2 = 17328 := by
    rw [mul_pow, sqrt3_sq]; norm_num
  have hpos : (0 : ℝ) ≤ 76 * Real.sqrt 3 := by positivity
  nlinarith [hsq, hpos]

theorem yA3_pos : 0 < yA3 := by
  rw [yA3]
  have hsq : (119744 * Real.sqrt 3) ^ 2 = 43015876608 := by
    rw [mul_pow, sqrt3_sq]; norm_num
  have hpos : (0 : ℝ) ≤ 119744 * Real.sqrt 3 := by positivity
  nlinarith [hsq, hpos]

theorem yB2_pos : 0 < yB2 := by
  rw [yB2]
  have hsq : (64 * Real.sqrt 3) ^ 2 = 12288 := by
    rw [mul_pow, sqrt3_sq]; norm_num
  have hpos : (0 : ℝ) ≤ 64 * Real.sqrt 3 := by positivity
  nlinarith [hsq, hpos]

theorem yB3_pos : 0 < yB3 := by
  rw [yB3]
  have hsq : (648 * Real.sqrt 3) ^ 2 = 1259712 := by
    rw [mul_pow, sqrt3_sq]; norm_num
  have hpos : (0 : ℝ) ≤ 648 * Real.sqrt 3 := by positivity
  nlinarith [hsq, hpos]

/-- A weighted sum of three squares with positive weights vanishes only when
all three entries vanish. -/
theorem weighted_sq_eq_zero {a b c w0 w1 w2 : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h : a * w0 ^ 2 + b * w1 ^ 2 + c * w2 ^ 2 = 0) :
    w0 = 0 ∧ w1 = 0 ∧ w2 = 0 := by
  have h0 : 0 ≤ a * w0 ^ 2 := mul_nonneg ha.le (sq_nonneg w0)
  have h1 : 0 ≤ b * w1 ^ 2 := mul_nonneg hb.le (sq_nonneg w1)
  have h2 : 0 ≤ c * w2 ^ 2 := mul_nonneg hc.le (sq_nonneg w2)
  have e0 : a * w0 ^ 2 = 0 := by linarith
  have e1 : b * w1 ^ 2 = 0 := by linarith
  have e2 : c * w2 ^ 2 = 0 := by linarith
  have z0 : w0 ^ 2 = 0 := by
    rcases mul_eq_zero.mp e0 with hh | hh
    · exact absurd hh (ne_of_gt ha)
    · exact hh
  have z1 : w1 ^ 2 = 0 := by
    rcases mul_eq_zero.mp e1 with hh | hh
    · exact absurd hh (ne_of_gt hb)
    · exact hh
  have z2 : w2 ^ 2 = 0 := by
    rcases mul_eq_zero.mp e2 with hh | hh
    · exact absurd hh (ne_of_gt hc)
    · exact hh
  exact ⟨sq_eq_zero_iff.mp z0, sq_eq_zero_iff.mp z1, sq_eq_zero_iff.mp z2⟩

theorem yuScaledA_weighted_nonneg (w0 w1 w2 : ℝ) :
    0 ≤ yA1 * w0 ^ 2 + yA2 * w1 ^ 2 + yA3 * w2 ^ 2 := by
  have h0 := mul_nonneg yA1_pos.le (sq_nonneg w0)
  have h1 := mul_nonneg yA2_pos.le (sq_nonneg w1)
  have h2 := mul_nonneg yA3_pos.le (sq_nonneg w2)
  linarith

theorem yuScaledB_weighted_nonneg (w0 w1 w2 : ℝ) :
    0 ≤ yB1 * w0 ^ 2 + yB2 * w1 ^ 2 + yB3 * w2 ^ 2 := by
  have h0 := mul_nonneg yB1_pos.le (sq_nonneg w0)
  have h1 := mul_nonneg yB2_pos.le (sq_nonneg w1)
  have h2 := mul_nonneg yB3_pos.le (sq_nonneg w2)
  linarith

/-- The first scaled Yu matrix is positive definite. -/
theorem yuScaledA_posDef (v : Fin 3 → ℝ) (hv : v ≠ 0) : 0 < qform3 yuScaledA v := by
  rw [yuScaledA_ldl]
  set w0 : ℝ := v 0 + yL21A * v 1 + yL31A * v 2 with hw0
  set w1 : ℝ := v 1 + yL32A * v 2 with hw1
  set w2 : ℝ := v 2 with hw2
  refine lt_of_le_of_ne (yuScaledA_weighted_nonneg w0 w1 w2) ?_
  intro hzero
  obtain ⟨z0, z1, z2⟩ := weighted_sq_eq_zero yA1_pos yA2_pos yA3_pos hzero.symm
  have hv2 : v 2 = 0 := by rw [← hw2]; exact z2
  have hv1 : v 1 = 0 := by
    rw [hw1, z2, mul_zero, add_zero] at z1
    exact z1
  have hv0 : v 0 = 0 := by
    rw [hw0, hv1, z2, mul_zero, add_zero, mul_zero, add_zero] at z0
    exact z0
  apply hv
  funext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

/-- The second scaled Yu matrix is positive definite. -/
theorem yuScaledB_posDef (v : Fin 3 → ℝ) (hv : v ≠ 0) : 0 < qform3 yuScaledB v := by
  rw [yuScaledB_ldl]
  set w0 : ℝ := v 0 + yL21B * v 1 + yL31B * v 2 with hw0
  set w1 : ℝ := v 1 + yL32B * v 2 with hw1
  set w2 : ℝ := v 2 with hw2
  refine lt_of_le_of_ne (yuScaledB_weighted_nonneg w0 w1 w2) ?_
  intro hzero
  obtain ⟨z0, z1, z2⟩ := weighted_sq_eq_zero yB1_pos yB2_pos yB3_pos hzero.symm
  have hv2 : v 2 = 0 := by rw [← hw2]; exact z2
  have hv1 : v 1 = 0 := by
    rw [hw1, z2, mul_zero, add_zero] at z1
    exact z1
  have hv0 : v 0 = 0 := by
    rw [hw0, hv1, z2, mul_zero, add_zero, mul_zero, add_zero] at z0
    exact z0
  apply hv
  funext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2


/-! ## Part A: the 27-cell rational interval certificate -/

/-- Left endpoint of the d-band of cell i. -/
def cellLo (i : Fin 27) : ℚ := (i.val : ℚ) / 200

/-- Right endpoint of the d-band of cell i. -/
def cellHi (i : Fin 27) : ℚ := ((i.val : ℚ) + 1) / 200

/-- Exact band endpoint for the budget-spread term. -/
def cellDelta (i : Fin 27) : ℚ := cellHi i - cellHi i ^ 2

/-- Clamped budget parameter that maximizes the envelope on the cell. -/
def cellClamp (i : Fin 27) : ℚ := min (max (1 / 14) (cellLo i)) (cellHi i)

/-- Envelope value at the clamped parameter. -/
def cellM (i : Fin 27) : ℚ := mBoundRat (cellClamp i)

def cellG : Fin 27 → ℚ :=
  ![141 / 625, 1081 / 5000, 2097 / 10000, 513 / 2500, 126 / 625, 99 / 500, 1953 / 10000, 121 / 625, 959 / 5000, 19 / 100, 473 / 2500, 1883 / 10000, 1883 / 10000, 933 / 5000, 461 / 2500, 911 / 5000, 361 / 2000, 1787 / 10000, 1773 / 10000, 22 / 125, 349 / 2000, 347 / 2000, 108 / 625, 1721 / 10000, 1717 / 10000, 43 / 250, 1733 / 10000]

def cellH : Fin 27 → ℚ :=
  ![73 / 5000, 101 / 5000, 121 / 5000, 137 / 5000, 299 / 10000, 4 / 125, 169 / 5000, 22 / 625, 363 / 10000, 93 / 2500, 379 / 10000, 383 / 10000, 77 / 2000, 77 / 2000, 77 / 2000, 383 / 10000, 379 / 10000, 93 / 2500, 363 / 10000, 22 / 625, 169 / 5000, 4 / 125, 299 / 10000, 137 / 5000, 121 / 5000, 101 / 5000, 73 / 5000]

def cellDeltaMax : Fin 27 → ℚ :=
  ![199 / 40000, 99 / 10000, 591 / 40000, 49 / 2500, 39 / 1600, 291 / 10000, 1351 / 40000, 24 / 625, 1719 / 40000, 19 / 400, 2079 / 40000, 141 / 2500, 2431 / 40000, 651 / 10000, 111 / 1600, 46 / 625, 3111 / 40000, 819 / 10000, 3439 / 40000, 9 / 100, 3759 / 40000, 979 / 10000, 4071 / 40000, 66 / 625, 7 / 64, 1131 / 10000, 4671 / 40000]

def cellMmax : Fin 27 → ℚ :=
  ![193 / 160000, 93 / 40000, 537 / 160000, 43 / 10000, 33 / 6400, 237 / 40000, 1057 / 160000, 9 / 1250, 1233 / 160000, 13 / 1600, 1353 / 160000, 87 / 10000, 1417 / 160000, 357 / 40000, 1 / 112, 57 / 6400, 11 / 1250, 1377 / 160000, 333 / 40000, 1273 / 160000, 3 / 400, 1113 / 160000, 253 / 40000, 897 / 160000, 3 / 625, 1 / 256, 117 / 40000]

def cellC : Fin 27 → ℚ :=
  ![555542193 / 6400000000, 29030297 / 400000000, 401142017 / 6400000000, 1381947 / 25000000, 315406817 / 6400000000, 17520041 / 400000000, 50249181 / 1280000000, 13938 / 390625, 206956817 / 6400000000, 11683897 / 400000000, 171464897 / 6400000000, 4911 / 200000, 146659937 / 6400000000, 8252561 / 400000000, 116424593 / 6400000000, 797441 / 50000000, 90271889 / 6400000000, 4980137 / 400000000, 71188417 / 6400000000, 249857 / 25000000, 57622593 / 6400000000, 3387721 / 400000000, 52844273 / 6400000000, 16633 / 2000000, 18317 / 2048000, 4151193 / 400000000, 85160097 / 6400000000]

/-- The tabulated cell spread equals the exact band endpoint difference. -/
theorem cell_delta_eq : ∀ i : Fin 27, cellDelta i = cellDeltaMax i := by decide +kernel

/-- The tabulated envelope values are the clamped envelope maxima. -/
theorem cell_m_eq : ∀ i : Fin 27, cellM i = cellMmax i := by decide +kernel

/-- The tabulated bracket values are exact brackets at the cell endpoints. -/
theorem cell_bracket_eq : ∀ i : Fin 27,
    crossPenaltyRat (cellG i) (cellH i) (cellDeltaMax i) = cellC i := by decide +kernel

/-- Every cell bracket strictly exceeds the cell envelope maximum. -/
theorem cell_cross_positive : ∀ i : Fin 27,
    cellMmax i < crossPenaltyRat (cellG i) (cellH i) (cellDeltaMax i) := by decide +kernel

/-- Every cell envelope maximum is strictly positive. -/
theorem cell_m_positive : ∀ i : Fin 27, 0 < cellMmax i := by decide +kernel

/-- Every cell has a positive lowered width. -/
theorem cell_g_positive : ∀ i : Fin 27, 0 < cellG i := by decide +kernel

/-- Cell margins: the lowered width beats the maximal spread. -/
theorem cell_margin : ∀ i : Fin 27,
    cellH i + cellDeltaMax i / 2 < cellG i := by decide +kernel

/-- Cell widths strictly domine the maximal spread. -/
theorem cell_h_lt_g : ∀ i : Fin 27, cellH i < cellG i := by decide +kernel

/-- Double the maximal spread stays below eight times the lowered width. -/
theorem cell_two_delta : ∀ i : Fin 27,
    cellDeltaMax i + cellDeltaMax i ≤ 8 * cellG i := by decide +kernel

/-- Exact minimal cell gap: 9622593 / 6400000000, attained in cell 20. -/
theorem cell_min_gap :
    (∀ i : Fin 27, (9622593 / 6400000000 : ℚ) ≤
      crossPenaltyRat (cellG i) (cellH i) (cellDeltaMax i) - cellMmax i)
      ∧ crossPenaltyRat (cellG 20) (cellH 20) (cellDeltaMax 20) - cellMmax 20
        = 9622593 / 6400000000 := by
  constructor <;> decide +kernel

/-- Cast bridge between the rational and real bracket functions. -/
theorem crossPenaltyRat_cast (g h d : ℚ) :
    ((crossPenaltyRat g h d : ℚ) : ℝ) = crossPenalty (g : ℝ) (h : ℝ) (d : ℝ) := by
  unfold crossPenaltyRat crossPenalty
  push_cast
  ring

/-- Cast bridge between the rational and real envelope functions. -/
theorem mBoundRat_cast (d : ℚ) : ((mBoundRat d : ℚ) : ℝ) = mBound (d : ℝ) := by
  unfold mBoundRat mBound
  push_cast
  ring

/-- The bracket is monotone increasing in the width variable. -/
theorem crossPenalty_mono_g {g g' h d : ℝ} (hgg : g ≤ g') (hgh : h ≤ g)
    (hd : d ≤ 2 * (g - h)) : crossPenalty g h d ≤ crossPenalty g' h d := by
  unfold crossPenalty
  nlinarith [hgg, hgh, hd]

/-- The bracket is antitone in the tail variable. -/
theorem crossPenalty_anti_h {g h h' d : ℝ} (hh : h ≤ h') (hh' : h' ≤ g) :
    crossPenalty g h' d ≤ crossPenalty g h d := by
  unfold crossPenalty
  nlinarith [hh, hh']

/-- The bracket is antitone in the spread variable. -/
theorem crossPenalty_anti_delta {g h d d' : ℝ} (hd : d ≤ d')
    (hdd : d + d' ≤ 8 * g) : crossPenalty g h d' ≤ crossPenalty g h d := by
  unfold crossPenalty
  nlinarith [hd, hdd]

/-- Cell assembly: on the admissible range of each cell, the bracket strictly
dominates the tabulated envelope maximum. -/
theorem cellAssembly (i : Fin 27) (g h d : ℝ)
    (hg : (cellG i : ℝ) ≤ g) (hh : h ≤ (cellH i : ℝ))
    (hd : d ≤ (cellDeltaMax i : ℝ)) (hh0 : 0 ≤ h) (hd0 : 0 ≤ d) :
    (cellMmax i : ℝ) < crossPenalty g h d := by
  have hhg : (cellH i : ℝ) < (cellG i : ℝ) := by exact_mod_cast cell_h_lt_g i
  have hmargin : (cellH i : ℝ) + (cellDeltaMax i : ℝ) / 2 ≤ (cellG i : ℝ) :=
    le_of_lt (by exact_mod_cast cell_margin i)
  have h8 : (cellDeltaMax i : ℝ) + (cellDeltaMax i : ℝ) ≤ 8 * (cellG i : ℝ) := by
    exact_mod_cast cell_two_delta i
  have hcert : (cellMmax i : ℝ) <
      crossPenalty (cellG i) (cellH i) (cellDeltaMax i) := by
    have hq : (((cellMmax i : ℚ) : ℝ)) <
        ((crossPenaltyRat (cellG i) (cellH i) (cellDeltaMax i) : ℚ) : ℝ) := by
      exact_mod_cast cell_cross_positive i
    rwa [crossPenaltyRat_cast] at hq
  have h1 : crossPenalty (cellG i) h d ≤ crossPenalty g h d := by
    apply crossPenalty_mono_g hg
    · linarith
    · linarith
  have h2 : crossPenalty (cellG i) (cellH i) d ≤ crossPenalty (cellG i) h d :=
    crossPenalty_anti_h hh hhg.le
  have h3 : crossPenalty (cellG i) (cellH i) (cellDeltaMax i) ≤
      crossPenalty (cellG i) (cellH i) d := by
    apply crossPenalty_anti_delta hd
    linarith
  linarith

/-- Scalar budget implication: a positive leak parameter forced below 2 d. -/
theorem budget_small_leak (i : Fin 27) (g h d r l : ℝ)
    (hg : (cellG i : ℝ) ≤ g) (hh : h ≤ (cellH i : ℝ))
    (hd : d ≤ (cellDeltaMax i : ℝ)) (hh0 : 0 ≤ h) (hd0 : 0 ≤ d)
    (hdpos : 0 < d) (hl : 0 ≤ l)
    (hM : mBound d ≤ (cellMmax i : ℝ))
    (hr : 7 * d / 4 - r ≤ mBound d)
    (hbudget : crossPenalty g h d * l ≤ 2 * d * (7 * d / 4 - r)) :
    l < 2 * d := by
  have hC : (cellMmax i : ℝ) < crossPenalty g h d :=
    cellAssembly i g h d hg hh hd hh0 hd0
  have hcpos : 0 < crossPenalty g h d := lt_trans (by exact_mod_cast cell_m_positive i) hC
  have h2 : crossPenalty g h d * l ≤ 2 * d * mBound d := by
    have h1 : 2 * d * (7 * d / 4 - r) ≤ 2 * d * mBound d :=
      mul_le_mul_of_nonneg_left hr (by linarith)
    linarith
  have h3 : 2 * d * mBound d < 2 * d * crossPenalty g h d := by
    have hm : mBound d < crossPenalty g h d := lt_of_le_of_lt hM hC
    exact mul_lt_mul_of_pos_left hm (by linarith)
  have step : crossPenalty g h d * l < crossPenalty g h d * (2 * d) := by
    linarith
  exact lt_of_mul_lt_mul_left step hcpos.le


/-! ## Continuous certificate data for the exact interval theorem -/

/-- Clamped band parameter for the quadratic budget spread. -/
def cellClampHalf (i : Fin 27) : ℚ := min (max (27 / 400) (cellLo i)) (cellHi i)

/-- The quadratic band spread at its clamped maximum. -/
def cellBand (i : Fin 27) : ℚ := cellClampHalf i * (27 / 200 - cellClampHalf i)

def cellCminData : Fin 27 → ℚ :=
  ![19 / 40, 93 / 200, 229 / 500, 453 / 1000, 449 / 1000, 89 / 200, 221 / 500, 11 / 25, 219 / 500, 109 / 250, 87 / 200, 217 / 500, 217 / 500, 217 / 500, 217 / 500, 217 / 500, 87 / 200, 109 / 250, 219 / 500, 11 / 25, 221 / 500, 89 / 200, 449 / 1000, 453 / 1000, 229 / 500, 93 / 200, 19 / 40]

def cellBandData : Fin 27 → ℚ :=
  ![13 / 20000, 1 / 800, 9 / 5000, 23 / 10000, 11 / 4000, 63 / 20000, 7 / 2000, 19 / 5000, 81 / 20000, 17 / 4000, 11 / 2500, 9 / 2000, 91 / 20000, 729 / 160000, 91 / 20000, 9 / 2000, 11 / 2500, 17 / 4000, 81 / 20000, 19 / 5000, 7 / 2000, 63 / 20000, 11 / 4000, 23 / 10000, 9 / 5000, 1 / 800, 13 / 20000]

/-- The recorded band spread matches the clamped definition. -/
theorem cell_band_eq : ∀ i : Fin 27, cellBand i = cellBandData i := by decide +kernel

/-- The band spread is nonnegative. -/
theorem cell_band_nonneg : ∀ i : Fin 27, 0 ≤ cellBand i := by decide +kernel

/-- The rounded small root dominates the exact square root term. -/
theorem cell_cmin_cover : ∀ i : Fin 27,
    (2 / 3) * (141 / 100) * cellBand i ≤ (1 / 2 - cellCminData i) ^ 2 := by
  decide +kernel

/-- The rounded small root is positive. -/
theorem cell_cmin_pos : ∀ i : Fin 27, 0 < cellCminData i := by decide +kernel

/-- The rounded small root stays below one half. -/
theorem cell_cmin_le_half : ∀ i : Fin 27, cellCminData i ≤ 1 / 2 := by decide +kernel

/-- The tabulated width floor is bounded by the rounded product. -/
theorem cell_gmin_le_prod : ∀ i : Fin 27,
    cellG i ≤ cellCminData i * min (cellCminData i) (1 / 2 - cellHi i) := by
  decide +kernel

/-- The rounded tail maximum dominates the exact square root term. -/
theorem cell_hmax_cover : ∀ i : Fin 27,
    ((57 : ℚ) / 100) ^ 2 * cellBand i ≤ (cellH i) ^ 2 := by
  decide +kernel

/-- The rounded tail maximum is nonnegative. -/
theorem cell_hmax_nonneg : ∀ i : Fin 27, 0 ≤ cellH i := by decide +kernel

/-- Cell right endpoints stay below one half. -/
theorem cell_hi_le_half : ∀ i : Fin 27, cellHi i ≤ 1 / 2 := by decide +kernel

/-- Cell endpoints are ordered. -/
theorem cell_lo_le_hi : ∀ i : Fin 27, cellLo i ≤ cellHi i := by
  intro i
  unfold cellLo cellHi
  apply div_le_div_of_nonneg_right _ (by norm_num)
  push_cast
  linarith

/-- The budget clamp stays inside its cell. -/
theorem clamp_mem_lo_hi (i : Fin 27) :
    cellLo i ≤ cellClamp i ∧ cellClamp i ≤ cellHi i := by
  unfold cellClamp
  exact ⟨le_min (le_max_right _ _) (cell_lo_le_hi i), min_le_right _ _⟩

/-- The band clamp stays inside its cell. -/
theorem clampHalf_mem_lo_hi (i : Fin 27) :
    cellLo i ≤ cellClampHalf i ∧ cellClampHalf i ≤ cellHi i := by
  unfold cellClampHalf
  exact ⟨le_min (le_max_right _ _) (cell_lo_le_hi i), min_le_right _ _⟩

/-- Real form of the band spread. -/
def bandR (i : Fin 27) : ℝ := (cellClampHalf i : ℝ) * (27 / 200 - (cellClampHalf i : ℝ))

/-- Cast bridge for the band spread. -/
theorem cell_band_cast (i : Fin 27) : (cellBand i : ℝ) = bandR i := by
  unfold cellBand bandR
  push_cast
  ring

/-- The tabulated envelope maximum is the envelope at the budget clamp. -/
theorem cellMmax_eq_mBound_clamp (i : Fin 27) :
    (cellMmax i : ℝ) = mBound ((cellClamp i) : ℝ) := by
  rw [← cell_m_eq i]
  unfold cellM
  exact mBoundRat_cast (cellClamp i)

/-- The band spread increases up to its vertex. -/
theorem uBand_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 27 / 400) :
    x * (27 / 200 - x) ≤ y * (27 / 200 - y) := by
  nlinarith

/-- The band spread decreases past its vertex. -/
theorem uBand_anti {x y : ℝ} (hx : 27 / 400 ≤ x) (hxy : x ≤ y) :
    y * (27 / 200 - y) ≤ x * (27 / 200 - x) := by
  nlinarith

/-- The envelope increases up to one fourteenth. -/
theorem mBound_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 14) :
    mBound x ≤ mBound y := by
  unfold mBound
  nlinarith

/-- The envelope decreases past one fourteenth. -/
theorem mBound_anti {x y : ℝ} (hx : 1 / 14 ≤ x) (hxy : x ≤ y) :
    mBound y ≤ mBound x := by
  unfold mBound
  nlinarith

/-- The spread term increases on the positive unit interval. -/
theorem delta_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    x - x ^ 2 ≤ y - y ^ 2 := by
  nlinarith


/-- Cell right endpoints stay below the budget cap. -/
theorem cell_hi_le_cap : ∀ i : Fin 27, cellHi i ≤ 27 / 200 := by decide +kernel

/-- Cell left endpoints are nonnegative. -/
theorem cell_lo_nonneg : ∀ i : Fin 27, 0 ≤ cellLo i := by decide +kernel

theorem rat_le_real {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Rat.cast_le.2 h

theorem rat_lt_real {a b : ℚ} (h : a < b) : (a : ℝ) < (b : ℝ) := Rat.cast_lt.2 h

/-- Casts commute with the rational minimum. -/
theorem cast_min_q (a b : ℚ) : ((min a b : ℚ) : ℝ) = min (a : ℝ) (b : ℝ) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
  · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]

/-- Casts commute with the rational maximum. -/
theorem cast_max_q (a b : ℚ) : ((max a b : ℚ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
  · rw [max_eq_left h, max_eq_left (by exact_mod_cast h)]

/-- The band spread of any point in a cell is bounded by the cell band. -/
theorem u_le_bandR (i : Fin 27) {d : ℝ} (hlo : (cellLo i : ℝ) ≤ d)
    (hhi : d ≤ (cellHi i : ℝ)) : d * (27 / 200 - d) ≤ bandR i := by
  have hd0 : 0 ≤ d := le_trans (rat_le_real (cell_lo_nonneg i)) hlo
  have hlh : (cellLo i : ℝ) ≤ (cellHi i : ℝ) := rat_le_real (cell_lo_le_hi i)
  unfold bandR
  by_cases hA : (cellHi i : ℝ) ≤ 27 / 400
  · have hc : (cellClampHalf i : ℝ) = (cellHi i : ℝ) := by
      unfold cellClampHalf
      rw [cast_min_q, cast_max_q]
      push_cast
      exact min_eq_right (le_trans hA (le_max_left _ _))
    rw [hc]
    exact uBand_mono hd0 hhi hA
  · push_neg at hA
    by_cases hB : 27 / 400 ≤ (cellLo i : ℝ)
    · have hc : (cellClampHalf i : ℝ) = (cellLo i : ℝ) := by
        unfold cellClampHalf
        rw [cast_min_q, cast_max_q]
        push_cast
        rw [max_eq_right hB, min_eq_left hlh]
      rw [hc]
      exact uBand_anti hB hlo
    · push_neg at hB
      have hc : (cellClampHalf i : ℝ) = 27 / 400 := by
        unfold cellClampHalf
        rw [cast_min_q, cast_max_q]
        push_cast
        rw [max_eq_left (le_of_lt hB), min_eq_left (le_of_lt hA)]
      rw [hc]
      by_cases hd : d ≤ 27 / 400
      · exact uBand_mono hd0 hd le_rfl
      · push_neg at hd
        exact uBand_anti (le_refl (27 / 400)) (le_of_lt hd)

/-- The envelope value of any point in a cell is bounded by the tabulated maximum. -/
theorem mBound_le_cellMmax (i : Fin 27) {d : ℝ} (hlo : (cellLo i : ℝ) ≤ d)
    (hhi : d ≤ (cellHi i : ℝ)) : mBound d ≤ (cellMmax i : ℝ) := by
  rw [cellMmax_eq_mBound_clamp]
  have hd0 : 0 ≤ d := le_trans (rat_le_real (cell_lo_nonneg i)) hlo
  have hlh : (cellLo i : ℝ) ≤ (cellHi i : ℝ) := rat_le_real (cell_lo_le_hi i)
  by_cases hA : (cellHi i : ℝ) ≤ 1 / 14
  · have hc : (cellClamp i : ℝ) = (cellHi i : ℝ) := by
      unfold cellClamp
      rw [cast_min_q, cast_max_q]
      push_cast
      exact min_eq_right (le_trans hA (le_max_left _ _))
    rw [hc]
    exact mBound_mono hd0 hhi hA
  · push_neg at hA
    by_cases hB : 1 / 14 ≤ (cellLo i : ℝ)
    · have hc : (cellClamp i : ℝ) = (cellLo i : ℝ) := by
        unfold cellClamp
        rw [cast_min_q, cast_max_q]
        push_cast
        rw [max_eq_right hB, min_eq_left hlh]
      rw [hc]
      exact mBound_anti hB hlo
    · push_neg at hB
      have hc : (cellClamp i : ℝ) = 1 / 14 := by
        unfold cellClamp
        rw [cast_min_q, cast_max_q]
        push_cast
        rw [max_eq_left (le_of_lt hB), min_eq_left (le_of_lt hA)]
      rw [hc]
      by_cases hd : d ≤ 1 / 14
      · exact mBound_mono hd0 hd le_rfl
      · push_neg at hd
        exact mBound_anti (le_refl (1 / 14)) (le_of_lt hd)

/-- Real cast of the rounded small root positivity. -/
theorem cell_cmin_pos_real (i : Fin 27) : (0 : ℝ) < (cellCminData i : ℝ) :=
  rat_lt_real (cell_cmin_pos i)

/-- Real cast of the rounded small root upper bound. -/
theorem cell_cmin_le_half_real (i : Fin 27) : (cellCminData i : ℝ) ≤ 1 / 2 := by
  simpa using rat_le_real (cell_cmin_le_half i)

/-- Real cast of the rounded tail maximum nonnegativity. -/
theorem cell_h_nonneg_real (i : Fin 27) : (0 : ℝ) ≤ (cellH i : ℝ) :=
  rat_le_real (cell_hmax_nonneg i)

/-- Real cast of the cell ordering. -/
theorem cell_lo_le_hi_real (i : Fin 27) : (cellLo i : ℝ) ≤ (cellHi i : ℝ) :=
  rat_le_real (cell_lo_le_hi i)

/-- Real cast of the cell cap. -/
theorem cell_hi_le_cap_real (i : Fin 27) : (cellHi i : ℝ) ≤ 27 / 200 := by
  simpa using rat_le_real (cell_hi_le_cap i)

/-- Real cast of the cell cap for one half. -/
theorem cell_hi_le_half_real (i : Fin 27) : (cellHi i : ℝ) ≤ 1 / 2 := by
  simpa using rat_le_real (cell_hi_le_half i)

/-- Real form of the spread endpoint difference. -/
theorem cellDeltaMax_eq_real (i : Fin 27) :
    (cellDeltaMax i : ℝ) = (cellHi i : ℝ) - (cellHi i : ℝ) ^ 2 := by
  have hq : (cellDeltaMax i : ℚ) = cellHi i - cellHi i ^ 2 := by
    rw [← cell_delta_eq i]
    exact rfl
  rw [hq]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- The spread term of any point in a cell is bounded by the cell spread maximum. -/
theorem delta_le_cellDeltaMax (i : Fin 27) {d : ℝ} (hlo : (cellLo i : ℝ) ≤ d)
    (hhi : d ≤ (cellHi i : ℝ)) {δ : ℝ} (hδ1 : δ ≤ d - d ^ 2) :
    δ ≤ (cellDeltaMax i : ℝ) := by
  have hd0 : 0 ≤ d := le_trans (rat_le_real (cell_lo_nonneg i)) hlo
  have hhalf : (cellHi i : ℝ) ≤ (1 : ℝ) / 2 := cell_hi_le_half_real i
  have hstep : d - d ^ 2 ≤ (cellHi i : ℝ) - (cellHi i : ℝ) ^ 2 :=
    delta_mono (x := d) (y := (cellHi i : ℝ)) hd0 hhi hhalf
  have hcast : (cellDeltaMax i : ℝ) = (cellHi i : ℝ) - (cellHi i : ℝ) ^ 2 :=
    cellDeltaMax_eq_real i
  rw [hcast]
  exact le_trans hδ1 hstep

/-- The tabulated width is bounded by the rounded small root. -/
theorem cellG_le_cmin (i : Fin 27) : cellG i ≤ cellCminData i := by
  have h := cell_gmin_le_prod i
  have hmin : min (cellCminData i) (1 / 2 - cellHi i) ≤ cellCminData i := min_le_left _ _
  have hc1 : cellCminData i ≤ 1 := by linarith [cell_cmin_le_half i]
  have hcpos : 0 ≤ cellCminData i := le_of_lt (cell_cmin_pos i)
  have hprod : cellCminData i * min (cellCminData i) (1 / 2 - cellHi i) ≤ cellCminData i := by
    calc cellCminData i * min (cellCminData i) (1 / 2 - cellHi i)
        ≤ cellCminData i * cellCminData i := mul_le_mul_of_nonneg_left hmin hcpos
      _ ≤ cellCminData i * 1 := mul_le_mul_of_nonneg_left hc1 hcpos
      _ = cellCminData i := mul_one _
  linarith

/-- Real cast of the tabulated width floor. -/
theorem cellG_le_cmin_real (i : Fin 27) : (cellG i : ℝ) ≤ (cellCminData i : ℝ) :=
  rat_le_real (cellG_le_cmin i)

/-- Real cast of the width product form. -/
theorem cell_gmin_prod_real (i : Fin 27) :
    (cellG i : ℝ) ≤
      (cellCminData i : ℝ) * min ((cellCminData i : ℝ)) (1 / 2 - (cellHi i : ℝ)) := by
  have hq := rat_le_real (cell_gmin_le_prod i)
  have hcast : (↑(cellCminData i * min (cellCminData i) (1 / 2 - cellHi i) : ℚ) : ℝ)
      = (cellCminData i : ℝ) * min ((cellCminData i : ℝ)) (1 / 2 - (cellHi i : ℝ)) := by
    push_cast
    ring
  rwa [hcast] at hq

/-- Real cast of the small-root cover inequality. -/
theorem cell_cmin_cover_real (i : Fin 27) :
    (2 / 3 : ℝ) * (141 / 100) * (cellBand i : ℝ) ≤
      ((1 / 2 : ℝ) - (cellCminData i : ℝ)) ^ 2 := by
  have hq := rat_le_real (cell_cmin_cover i)
  have hL : (↑((2 / 3) * (141 / 100) * cellBand i : ℚ) : ℝ) =
      (2 / 3 : ℝ) * (141 / 100) * (cellBand i : ℝ) := by push_cast; ring
  have hR : (↑((1 / 2 - cellCminData i) ^ 2 : ℚ) : ℝ) =
      ((1 / 2 : ℝ) - (cellCminData i : ℝ)) ^ 2 := by push_cast; ring
  rwa [hL, hR] at hq

/-- Real cast of the tail cover inequality. -/
theorem cell_hmax_cover_real (i : Fin 27) :
    ((57 : ℝ) / 100) ^ 2 * (cellBand i : ℝ) ≤ ((cellH i : ℝ)) ^ 2 := by
  have hq := rat_le_real (cell_hmax_cover i)
  have hL : (↑(((57 : ℚ) / 100) ^ 2 * cellBand i : ℚ) : ℝ) =
      ((57 : ℝ) / 100) ^ 2 * (cellBand i : ℝ) := by push_cast; ring
  have hR : (↑((cellH i) ^ 2 : ℚ) : ℝ) = (cellH i : ℝ) ^ 2 := by push_cast; ring
  rwa [hL, hR] at hq

set_option maxHeartbeats 800000 in
/-- The rounded small root is bounded by the exact square-root coefficient. -/
theorem cellCmin_le_sqrtCoeff (i : Fin 27) {d : ℝ} (hlo : (cellLo i : ℝ) ≤ d)
    (hhi : d ≤ (cellHi i : ℝ)) (hd : 0 ≤ d) :
    (cellCminData i : ℝ) ≤
      1 / 2 - Real.sqrt (2 / 3 * (141 / 100) * (d * (27 / 200 - d))) := by
  have hu : d * (27 / 200 - d) ≤ (cellBand i : ℝ) := by
    rw [cell_band_cast]
    exact u_le_bandR i hlo hhi
  have hcoef : (0 : ℝ) < 2 / 3 * (141 / 100) := by norm_num
  have hstep := mul_le_mul_of_nonneg_left hu (le_of_lt hcoef)
  have hWle := le_trans hstep (cell_cmin_cover_real i)
  have hcap : d ≤ 27 / 200 := le_trans hhi (cell_hi_le_cap_real i)
  have hu0 : 0 ≤ d * (27 / 200 - d) := mul_nonneg hd (by linarith)
  have hc0 : (0 : ℝ) ≤ 2 / 3 * (141 / 100) := by norm_num
  have hWnn : 0 ≤ 2 / 3 * (141 / 100) * (d * (27 / 200 - d)) := mul_nonneg hc0 hu0
  have hCnn : (0 : ℝ) ≤ 1 / 2 - (cellCminData i : ℝ) := by
    linarith [cell_cmin_le_half_real i]
  have hsq : Real.sqrt (2 / 3 * (141 / 100) * (d * (27 / 200 - d))) ^ 2 ≤
      ((1 / 2 : ℝ) - (cellCminData i : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt hWnn]
    exact hWle
  have hle := (abs_le_of_sq_le_sq' hsq hCnn).2
  linarith

/-- The tabulated width is bounded by the exact square-root coefficient. -/
theorem cellG_le_sqrtCoeff (i : Fin 27) {d : ℝ} (hlo : (cellLo i : ℝ) ≤ d)
    (hhi : d ≤ (cellHi i : ℝ)) (hd : 0 ≤ d) :
    (cellG i : ℝ) ≤
      1 / 2 - Real.sqrt (2 / 3 * (141 / 100) * (d * (27 / 200 - d))) :=
  le_trans (cellG_le_cmin_real i) (cellCmin_le_sqrtCoeff i hlo hhi hd)

/-- The width lower bound from the exact square-root hypothesis. -/
theorem cellG_le_of_sqrt (i : Fin 27) {d g : ℝ} (hlo : (cellLo i : ℝ) ≤ d)
    (hhi : d ≤ (cellHi i : ℝ)) (hd : 0 ≤ d)
    (hg1 : (1 / 2 - Real.sqrt (2 / 3 * (141 / 100) * (d * (27 / 200 - d)))) *
      min (1 / 2 - Real.sqrt (2 / 3 * (141 / 100) * (d * (27 / 200 - d)))) (1 / 2 - d) ≤ g) :
    (cellG i : ℝ) ≤ g := by
  have hcmin_le := cellCmin_le_sqrtCoeff i hlo hhi hd
  have hcminpos : (0 : ℝ) < (cellCminData i : ℝ) := cell_cmin_pos_real i
  have hpos : (0 : ℝ) <
      1 / 2 - Real.sqrt (2 / 3 * (141 / 100) * (d * (27 / 200 - d))) :=
    lt_of_lt_of_le hcminpos hcmin_le
  have h1 : 1 / 2 - (cellHi i : ℝ) ≤ 1 / 2 - d := by linarith
  have hmin : min ((cellCminData i : ℝ)) (1 / 2 - (cellHi i : ℝ)) ≤
      min (1 / 2 - Real.sqrt (2 / 3 * (141 / 100) * (d * (27 / 200 - d)))) (1 / 2 - d) :=
    min_le_min hcmin_le h1
  have hm0 : (0 : ℝ) ≤ min ((cellCminData i : ℝ)) (1 / 2 - (cellHi i : ℝ)) :=
    le_min (le_of_lt hcminpos) (by linarith [cell_hi_le_half_real i])
  have hprod : (cellCminData i : ℝ) * min ((cellCminData i : ℝ)) (1 / 2 - (cellHi i : ℝ)) ≤
      (1 / 2 - Real.sqrt (2 / 3 * (141 / 100) * (d * (27 / 200 - d)))) *
        min (1 / 2 - Real.sqrt (2 / 3 * (141 / 100) * (d * (27 / 200 - d)))) (1 / 2 - d) :=
    mul_le_mul hcmin_le hmin hm0 (le_of_lt hpos)
  linarith [cell_gmin_prod_real i]

set_option maxHeartbeats 400000 in
/-- The tail upper bound from the exact square-root hypothesis. -/
theorem cellH_ge_of_sqrt (i : Fin 27) {d h : ℝ} (hlo : (cellLo i : ℝ) ≤ d)
    (hhi : d ≤ (cellHi i : ℝ)) (hd : 0 ≤ d)
    (hh1 : h ≤ 57 / 100 * Real.sqrt (d * (27 / 200 - d))) :
    h ≤ (cellH i : ℝ) := by
  have hu : d * (27 / 200 - d) ≤ (cellBand i : ℝ) := by
    rw [cell_band_cast]
    exact u_le_bandR i hlo hhi
  have hcoef : (0 : ℝ) < ((57 : ℝ) / 100) ^ 2 := by norm_num
  have hstep := mul_le_mul_of_nonneg_left hu (le_of_lt hcoef)
  have hWle := le_trans hstep (cell_hmax_cover_real i)
  have hcap : d ≤ 27 / 200 := le_trans hhi (cell_hi_le_cap_real i)
  have hu0 : 0 ≤ d * (27 / 200 - d) := mul_nonneg hd (by linarith)
  have hsq : (57 / 100 * Real.sqrt (d * (27 / 200 - d))) ^ 2 ≤ ((cellH i : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hu0]
    exact hWle
  have hHnn : (0 : ℝ) ≤ (cellH i : ℝ) := cell_h_nonneg_real i
  have habs := abs_le_of_sq_le_sq' hsq hHnn
  linarith [habs.2]

/-- Real value of a cell left endpoint. -/
theorem cellLo_val (n : ℕ) (hn : n < 27) :
    (cellLo ⟨n, hn⟩ : ℝ) = (n : ℝ) / 200 := by
  unfold cellLo
  push_cast
  ring

/-- Real value of a cell right endpoint. -/
theorem cellHi_val (n : ℕ) (hn : n < 27) :
    (cellHi ⟨n, hn⟩ : ℝ) = ((n : ℝ) + 1) / 200 := by
  unfold cellHi
  push_cast
  ring

/-- Every point of the capped interval lies in one of the twenty-seven cells. -/
theorem exists_cell {d : ℝ} (hd : 0 ≤ d) (hD : d ≤ 27 / 200) :
    ∃ k : Fin 27, (cellLo k : ℝ) ≤ d ∧ d ≤ (cellHi k : ℝ) := by
  have h200 : (0 : ℝ) ≤ 200 * d := by linarith
  have h1 : ((Nat.floor (200 * d) : ℕ) : ℝ) ≤ 200 * d := Nat.floor_le h200
  have h2 : 200 * d < ((Nat.floor (200 * d) : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one (200 * d)
  have hle27 : 200 * d ≤ 27 := by linarith
  have hn27 : Nat.floor (200 * d) ≤ 27 := by
    have hcast : ((Nat.floor (200 * d) : ℕ) : ℝ) ≤ 27 := by linarith
    exact_mod_cast hcast
  by_cases hcase : Nat.floor (200 * d) ≤ 26
  · refine ⟨⟨Nat.floor (200 * d), by omega⟩, ?_, ?_⟩
    · rw [cellLo_val (Nat.floor (200 * d)) (by omega)]
      linarith
    · rw [cellHi_val (Nat.floor (200 * d)) (by omega)]
      linarith
  · have h27 : Nat.floor (200 * d) = 27 := by omega
    have hd27 : d = 27 / 200 := by
      have hge : (27 : ℝ) ≤ 200 * d := by
        calc (27 : ℝ) = ((Nat.floor (200 * d) : ℕ) : ℝ) := by rw [h27]; norm_num
          _ ≤ 200 * d := h1
      linarith
    refine ⟨⟨26, by omega⟩, ?_, ?_⟩
    · rw [cellLo_val 26 (by omega)]
      linarith
    · rw [cellHi_val 26 (by omega)]
      linarith

/-- The exact scalar budget implication of the rank-three endpoint route. -/
theorem interval27 (d g h δ : ℝ) (hd : 0 ≤ d) (hD : d ≤ 27 / 200) (hg : 0 ≤ g)
    (hg1 : (1 / 2 - Real.sqrt (2 / 3 * (141 / 100) * (d * (27 / 200 - d)))) *
      min (1 / 2 - Real.sqrt (2 / 3 * (141 / 100) * (d * (27 / 200 - d)))) (1 / 2 - d) ≤ g)
    (hh : 0 ≤ h) (hh1 : h ≤ 57 / 100 * Real.sqrt (d * (27 / 200 - d)))
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ d - d ^ 2) :
    d / 4 - 7 * d ^ 2 / 4 < 2 * (g - h) ^ 2 - 2 * δ * g + δ ^ 2 / 4 := by
  obtain ⟨k, hlo, hhi⟩ := exists_cell hd hD
  have hG := cellG_le_of_sqrt k hlo hhi hd hg1
  have hH := cellH_ge_of_sqrt k hlo hhi hd hh1
  have hDlt := delta_le_cellDeltaMax k hlo hhi hδ1
  have hM := mBound_le_cellMmax k hlo hhi
  have hcert := cellAssembly k g h δ hG hH hDlt hh hδ
  unfold crossPenalty at hcert
  have hm : d / 4 - 7 * d ^ 2 / 4 = mBound d := by
    unfold mBound
    ring
  rw [hm]
  linarith

/-- The three-vector of coordinates used by the Yu endpoint forms. -/
def uvec3 (a b c : ℝ) : Fin 3 → ℝ := ![a, b, c]

/-- Quadratic form identity for the first scaled Yu matrix. -/
theorem yuScaledA_form (a b c : ℝ) :
    qform3 yuScaledA (uvec3 a b c)
      = 4 * Real.sqrt 3 * (Real.sqrt 3 - 1 / 2) * (a ^ 2 + b ^ 2 + c ^ 2)
        + 4 * Real.sqrt 3 * (1 / 2 - 4 * Real.sqrt 3 / 9) * (a + b + c) ^ 2
        - ((a + b) ^ 2 + a ^ 2) := by
  simp [qform3, yuScaledA, uvec3, Fin.sum_univ_three]
  ring_nf
  rw [sqrt3_sq]
  ring

/-- Quadratic form identity for the second scaled Yu matrix. -/
theorem yuScaledB_form (a b c : ℝ) :
    qform3 yuScaledB (uvec3 a b c)
      = 4 * Real.sqrt 3 * (Real.sqrt 3 - 1 / 2) * (a ^ 2 + b ^ 2 + c ^ 2)
        + 4 * Real.sqrt 3 * (1 / 2 - 4 * Real.sqrt 3 / 9) * (a + b + c) ^ 2
        - 3 * a ^ 2 := by
  simp [qform3, yuScaledB, uvec3, Fin.sum_univ_three]
  ring_nf
  rw [sqrt3_sq]
  ring

/-- Vanishing of the coordinate three-vector means all coordinates vanish. -/
theorem uvec3_ne_zero {a b c : ℝ} (hs : 3 / 2 ≤ a + b + c) : uvec3 a b c ≠ 0 := by
  intro hzero
  have h0 : a = 0 := by simpa [uvec3] using congrFun hzero 0
  have h1 : b = 0 := by simpa [uvec3] using congrFun hzero 1
  have h2 : c = 0 := by simpa [uvec3] using congrFun hzero 2
  linarith

set_option maxHeartbeats 800000 in
/-- The first Yu positive-definiteness consequence with two negative columns. -/
theorem yu_pd_two (a b c : ℝ) (hs : 3 / 2 ≤ a + b + c) :
    Real.sqrt 3 < (a + b + c) ^ 2 / 2 + (Real.sqrt 3 - 1 / 2) * (a ^ 2 + b ^ 2 + c ^ 2) -
      ((a + b) ^ 2 + a ^ 2) / (4 * Real.sqrt 3) := by
  set L := Real.sqrt 3 with hL
  have hL2 : L ^ 2 = 3 := by rw [hL]; exact sqrt3_sq
  have hLpos : 0 < L := by rw [hL]; positivity
  have hne : uvec3 a b c ≠ 0 := uvec3_ne_zero hs
  have hq : 0 < qform3 yuScaledA (uvec3 a b c) := yuScaledA_posDef _ hne
  have hform := yuScaledA_form a b c
  rw [← hL] at hform
  have hs2 : (9 : ℝ) / 4 ≤ (a + b + c) ^ 2 := by nlinarith
  have hkey : 4 * L * ((a + b + c) ^ 2 / 2 + (L - 1 / 2) * (a ^ 2 + b ^ 2 + c ^ 2) -
        ((a + b) ^ 2 + a ^ 2) / (4 * L))
      = qform3 yuScaledA (uvec3 a b c) + 16 * L ^ 2 * (a + b + c) ^ 2 / 9 := by
    rw [hform]
    field_simp
    ring_nf
  have hlt : 4 * L * L < 4 * L * ((a + b + c) ^ 2 / 2 + (L - 1 / 2) * (a ^ 2 + b ^ 2 + c ^ 2) -
      ((a + b) ^ 2 + a ^ 2) / (4 * L)) := by
    rw [hkey]
    nlinarith [hq, hs2, hL2]
  have hfin := lt_of_mul_lt_mul_left hlt (le_of_lt (by positivity : (0 : ℝ) < 4 * L))
  exact hfin

set_option maxHeartbeats 800000 in
/-- The second Yu positive-definiteness consequence with three negative columns. -/
theorem yu_pd_three (a b c : ℝ) (hs : 3 / 2 ≤ a + b + c) :
    Real.sqrt 3 < (a + b + c) ^ 2 / 2 + (Real.sqrt 3 - 1 / 2) * (a ^ 2 + b ^ 2 + c ^ 2) -
      (3 * a ^ 2) / (4 * Real.sqrt 3) := by
  set L := Real.sqrt 3 with hL
  have hL2 : L ^ 2 = 3 := by rw [hL]; exact sqrt3_sq
  have hLpos : 0 < L := by rw [hL]; positivity
  have hne : uvec3 a b c ≠ 0 := uvec3_ne_zero hs
  have hq : 0 < qform3 yuScaledB (uvec3 a b c) := yuScaledB_posDef _ hne
  have hform := yuScaledB_form a b c
  rw [← hL] at hform
  have hs2 : (9 : ℝ) / 4 ≤ (a + b + c) ^ 2 := by nlinarith
  have hkey : 4 * L * ((a + b + c) ^ 2 / 2 + (L - 1 / 2) * (a ^ 2 + b ^ 2 + c ^ 2) -
        (3 * a ^ 2) / (4 * L))
      = qform3 yuScaledB (uvec3 a b c) + 16 * L ^ 2 * (a + b + c) ^ 2 / 9 := by
    rw [hform]
    field_simp
    ring_nf
  have hlt : 4 * L * L < 4 * L * ((a + b + c) ^ 2 / 2 + (L - 1 / 2) * (a ^ 2 + b ^ 2 + c ^ 2) -
      (3 * a ^ 2) / (4 * L)) := by
    rw [hkey]
    nlinarith [hq, hs2, hL2]
  have hfin := lt_of_mul_lt_mul_left hlt (le_of_lt (by positivity : (0 : ℝ) < 4 * L))
  exact hfin

end

end RankThreeEndpoint
