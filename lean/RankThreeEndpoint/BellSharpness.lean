import RankThreeEndpoint.Defs
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.SplitIfs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Fin

open scoped ComplexOrder

/-!
# RankThreeEndpoint.BellSharpness

The sharp two-qubit Bell PT (transpose) witness, padded to every finite
local dimension pair (m, n) with 2 <= m and 2 <= n.

The witness is the swap operator on the leading 2 x 2 block, halved:
W = (1/2) S.  This file proves, for every such (m, n):

* W is Hermitian;
* W has trace one;
* W is complex block positive: the quadratic form of every product vector
  u (x) v is nonnegative;
* the leading block carries the explicit eigenvectors with eigenvalues
  1/2, 1/2, 1/2 (symmetric block) and -1/2 (antisymmetric block), every
  vector vanishing on the block is killed by W;
* W splits as (1/2) (Ppos - Pneg) with explicit orthogonal block
  projections of traces three and one.
-/

namespace RankThreeEndpoint

noncomputable section

/-- The two-value index embedding into Fin m. -/
def pad (m : ℕ) (hm : 2 ≤ m) (i : Fin 2) : Fin m := ⟨i.val, by omega⟩

/-- Distinct two-value indices remain distinct. -/
lemma pad_zero_ne_one (m : ℕ) (hm : 2 ≤ m) : pad m hm 0 ≠ pad m hm 1 := by
  intro h
  have hv : (pad m hm 0).val = (pad m hm 1).val := congrArg Fin.val h
  simp [pad] at hv

/-- Distinct two-value indices remain distinct, opposite order. -/
lemma pad_one_ne_zero (m : ℕ) (hm : 2 ≤ m) : pad m hm 1 ≠ pad m hm 0 :=
  Ne.symm (pad_zero_ne_one m hm)

/-- A local block index of the padded witness. -/
def bIdx (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (u v : Fin 2) : Fin m × Fin n :=
  (pad m hm u, pad n hn v)

/-- Block indices are equal exactly when both local coordinates agree. -/
lemma bIdx_inj {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {u v u' v' : Fin 2} :
    bIdx m n hm hn u v = bIdx m n hm hn u' v' ↔ u = u' ∧ v = v' := by
  constructor
  · intro h
    have hf : (pad m hm u).val = (pad m hm u').val :=
      congrArg (fun p : Fin m × Fin n => p.1.val) h
    have hs : (pad n hn v).val = (pad n hn v').val :=
      congrArg (fun p : Fin m × Fin n => p.2.val) h
    have huval : (u : ℕ) = (u' : ℕ) := by simpa [pad] using hf
    have hvval : (v : ℕ) = (v' : ℕ) := by simpa [pad] using hs
    exact ⟨Fin.ext huval, Fin.ext hvval⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The two values of Fin 2 are distinct. -/
lemma fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide

/-- The two values of Fin 2 are distinct, opposite order. -/
lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

/-- Padded Bell PT witness on Fin m x Fin n. -/
def bellW (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  (((1 : ℝ) / 2) : ℂ) •
    (Matrix.single (bIdx m n hm hn 0 0) (bIdx m n hm hn 0 0) 1
      + Matrix.single (bIdx m n hm hn 1 1) (bIdx m n hm hn 1 1) 1
      + Matrix.single (bIdx m n hm hn 0 1) (bIdx m n hm hn 1 0) 1
      + Matrix.single (bIdx m n hm hn 1 0) (bIdx m n hm hn 0 1) 1)

/-- The witness is a symmetric matrix. -/
theorem bellW_transpose (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix.transpose (bellW m n hm hn) = bellW m n hm hn := by
  simp [bellW, add_comm, add_left_comm]

/-- Every entry of the witness is real, so complex conjugation fixes it. -/
theorem bellW_entries_real (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (x y : Fin m × Fin n) :
    star (bellW m n hm hn x y) = bellW m n hm hn x y := by
  simp [bellW, Matrix.smul_apply, Matrix.single, Matrix.of_apply,
    smul_eq_mul, star_add]

/-- The witness is Hermitian. -/
theorem bellW_hermitian (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix.conjTranspose (bellW m n hm hn) = bellW m n hm hn := by
  have hT := bellW_transpose m n hm hn
  ext x y
  simp only [Matrix.conjTranspose_apply]
  have hxy : bellW m n hm hn y x = bellW m n hm hn x y := by
    have h1 : bellW m n hm hn y x = Matrix.transpose (bellW m n hm hn) x y :=
      (Matrix.transpose_apply (M := bellW m n hm hn) x y).symm
    rw [h1, hT]
  rw [hxy, bellW_entries_real]

/-! ## Trace of a single entry matrix, and the witness trace -/

/-- The trace of a single-entry matrix. -/
lemma trace_single {α : Type} [Fintype α] [DecidableEq α] (a b : α) (c : ℂ) :
    Matrix.trace (Matrix.single a b c) = if a = b then c else 0 := by
  have h : Matrix.trace (Matrix.single a b c) = if b = a then c else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.single, Matrix.of_apply]
    rw [show (∑ i, (if a = i ∧ b = i then c else 0))
        = ∑ i, (if a = i then (if b = i then c else 0) else 0) from by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hai : a = i <;> simp [hai]]
    rw [Finset.sum_ite_eq]
    simp
  rw [h]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab]

/-- The padded witness has trace one. -/
theorem bellW_trace (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix.trace (bellW m n hm hn) = 1 := by
  simp [bellW, bIdx_inj,
    Matrix.trace_add, smul_eq_mul]
  norm_num

/-! ## Complex block positivity -/

/-- The quadratic form of a single-entry matrix against a vector. -/
lemma dotquad_single {α : Type} [Fintype α] [DecidableEq α] (c : α → ℂ) (a b : α) :
    ∑ x, star (c x) * Matrix.mulVec (Matrix.single a b (1 : ℂ)) c x =
      star (c a) * c b := by
  rw [Matrix.single_mulVec]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [hx]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- The double quadratic sum in dot-product form. -/
lemma dotquad_conn {α : Type} [Fintype α] (c : α → ℂ) (W : Matrix α α ℂ) :
    (∑ x, ∑ y, star (c x) * W x y * c y) =
      dotProduct (fun x => star (c x)) (Matrix.mulVec W c) := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Complex block positivity of the padded witness: every product vector has
nonnegative quadratic form. -/
theorem bellW_quad_re (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (u : Fin m → ℂ) (v : Fin n → ℂ) :
    0 ≤ (dotProduct (fun x => star (u x.1 * v x.2))
      (Matrix.mulVec (bellW m n hm hn) (fun x => u x.1 * v x.2))).re := by
  set c : Fin m × Fin n → ℂ := fun x => u x.1 * v x.2 with hc
  have h1 : dotProduct (fun x => star (c x))
      (Matrix.mulVec (Matrix.single (bIdx m n hm hn 0 0) (bIdx m n hm hn 0 0) 1) c)
      = star (c (bIdx m n hm hn 0 0)) * c (bIdx m n hm hn 0 0) := by
    simpa [dotProduct] using dotquad_single c (bIdx m n hm hn 0 0) (bIdx m n hm hn 0 0)
  have h2 : dotProduct (fun x => star (c x))
      (Matrix.mulVec (Matrix.single (bIdx m n hm hn 1 1) (bIdx m n hm hn 1 1) 1) c)
      = star (c (bIdx m n hm hn 1 1)) * c (bIdx m n hm hn 1 1) := by
    simpa [dotProduct] using dotquad_single c (bIdx m n hm hn 1 1) (bIdx m n hm hn 1 1)
  have h3 : dotProduct (fun x => star (c x))
      (Matrix.mulVec (Matrix.single (bIdx m n hm hn 0 1) (bIdx m n hm hn 1 0) 1) c)
      = star (c (bIdx m n hm hn 0 1)) * c (bIdx m n hm hn 1 0) := by
    simpa [dotProduct] using dotquad_single c (bIdx m n hm hn 0 1) (bIdx m n hm hn 1 0)
  have h4 : dotProduct (fun x => star (c x))
      (Matrix.mulVec (Matrix.single (bIdx m n hm hn 1 0) (bIdx m n hm hn 0 1) 1) c)
      = star (c (bIdx m n hm hn 1 0)) * c (bIdx m n hm hn 0 1) := by
    simpa [dotProduct] using dotquad_single c (bIdx m n hm hn 1 0) (bIdx m n hm hn 0 1)
  rw [bellW, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    dotProduct_smul, dotProduct_add, dotProduct_add, dotProduct_add, h1, h2, h3, h4]
  set A : ℂ := star (u (pad m hm 0)) * v (pad n hn 0)
    + star (u (pad m hm 1)) * v (pad n hn 1) with hA
  have hq : star (c (bIdx m n hm hn 0 0)) * c (bIdx m n hm hn 0 0)
      + star (c (bIdx m n hm hn 1 1)) * c (bIdx m n hm hn 1 1)
      + star (c (bIdx m n hm hn 0 1)) * c (bIdx m n hm hn 1 0)
      + star (c (bIdx m n hm hn 1 0)) * c (bIdx m n hm hn 0 1)
      = A * star A := by
    simp only [hc, star_mul, star_add, star_star, bIdx, hA]
    ring
  rw [hq]
  have hnorm : A * star A = ((A.re * A.re + A.im * A.im : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [hnorm]
  have hcast : ((((1 : ℝ) / 2) : ℂ) • (((A.re * A.re + A.im * A.im : ℝ)) : ℂ))
      = ((((1 : ℝ) / 2) * (A.re * A.re + A.im * A.im) : ℝ) : ℂ) := by
    rw [smul_eq_mul]
    push_cast
    ring
  rw [hcast]
  simp only [Complex.ofReal_re]
  nlinarith [sq_nonneg A.re, sq_nonneg A.im]

/-! ## Unit block vectors and their eigen-relations -/

/-- Unit vector supported at one block index. -/
def bVec (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (u v : Fin 2) : Fin m × Fin n → ℂ :=
  fun x => if x = bIdx m n hm hn u v then 1 else 0

/-- The witness acts as one half on the 00 block vector. -/
theorem bellW_mulVec_00 (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix.mulVec (bellW m n hm hn) (bVec m n hm hn 0 0)
      = (((1 : ℝ) / 2) : ℂ) • bVec m n hm hn 0 0 := by
  funext x
  simp [bellW, bVec, Matrix.add_mulVec, Matrix.single_mulVec,
    Function.update_apply, bIdx_inj]

/-- The witness acts as one half on the 11 block vector. -/
theorem bellW_mulVec_11 (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix.mulVec (bellW m n hm hn) (bVec m n hm hn 1 1)
      = (((1 : ℝ) / 2) : ℂ) • bVec m n hm hn 1 1 := by
  funext x
  simp [bellW, bVec, Matrix.add_mulVec, Matrix.single_mulVec,
    Function.update_apply, bIdx_inj]

/-- The witness acts as one half on the 01 plus 10 block vector. -/
theorem bellW_mulVec_sum (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix.mulVec (bellW m n hm hn) (bVec m n hm hn 0 1 + bVec m n hm hn 1 0)
      = (((1 : ℝ) / 2) : ℂ) • (bVec m n hm hn 0 1 + bVec m n hm hn 1 0) := by
  funext x
  simp [bellW, bVec, Matrix.add_mulVec, Matrix.single_mulVec,
    Function.update_apply, bIdx_inj]
  split_ifs <;> ring

/-- The witness acts as minus one half on the 01 minus 10 block vector. -/
theorem bellW_mulVec_diff (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix.mulVec (bellW m n hm hn) (bVec m n hm hn 0 1 - bVec m n hm hn 1 0)
      = -(((1 : ℝ) / 2) : ℂ) • (bVec m n hm hn 0 1 - bVec m n hm hn 1 0) := by
  funext x
  simp [bellW, bVec, Matrix.add_mulVec, Matrix.single_mulVec,
    Function.update_apply, bIdx_inj]
  split_ifs <;> ring

/-- The witness kills every vector vanishing on the block. -/
theorem bellW_mulVec_eq_zero (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (v : Fin m × Fin n → ℂ)
    (h00 : v (bIdx m n hm hn 0 0) = 0) (h11 : v (bIdx m n hm hn 1 1) = 0)
    (h01 : v (bIdx m n hm hn 0 1) = 0) (h10 : v (bIdx m n hm hn 1 0) = 0) :
    Matrix.mulVec (bellW m n hm hn) v = 0 := by
  funext x
  simp [bellW, Matrix.add_mulVec, Matrix.single_mulVec,
    h00, h11, h01, h10]

/-! ## The explicit block projections -/

/-- Explicit projector onto the symmetric part of the block, trace three. -/
def bellPpos (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  Matrix.single (bIdx m n hm hn 0 0) (bIdx m n hm hn 0 0) 1
    + Matrix.single (bIdx m n hm hn 1 1) (bIdx m n hm hn 1 1) 1
    + (((1 : ℝ) / 2) : ℂ) •
      (Matrix.single (bIdx m n hm hn 0 1) (bIdx m n hm hn 0 1) 1
        + Matrix.single (bIdx m n hm hn 0 1) (bIdx m n hm hn 1 0) 1
        + Matrix.single (bIdx m n hm hn 1 0) (bIdx m n hm hn 0 1) 1
        + Matrix.single (bIdx m n hm hn 1 0) (bIdx m n hm hn 1 0) 1)

/-- Explicit projector onto the antisymmetric part of the block, trace one. -/
def bellPneg (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  (((1 : ℝ) / 2) : ℂ) •
    (Matrix.single (bIdx m n hm hn 0 1) (bIdx m n hm hn 0 1) 1
      - Matrix.single (bIdx m n hm hn 0 1) (bIdx m n hm hn 1 0) 1
      - Matrix.single (bIdx m n hm hn 1 0) (bIdx m n hm hn 0 1) 1
      + Matrix.single (bIdx m n hm hn 1 0) (bIdx m n hm hn 1 0) 1)

/-- The witness splits as one half of the difference of the two projections. -/
theorem bellW_decomp (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    bellW m n hm hn
      = (((1 : ℝ) / 2) : ℂ) • bellPpos m n hm hn
        - (((1 : ℝ) / 2) : ℂ) • bellPneg m n hm hn := by
  ext x y
  simp [bellW, bellPpos, bellPneg, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.single, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The positive block projection has trace three. -/
theorem bellPpos_trace (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix.trace (bellPpos m n hm hn) = 3 := by
  simp [bellPpos, bIdx_inj,
    Matrix.trace_add, smul_eq_mul]
  norm_num

/-- The negative block projection has trace one. -/
theorem bellPneg_trace (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix.trace (bellPneg m n hm hn) = 1 := by
  simp [bellPneg, bIdx_inj,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  norm_num

/-! ## Amplitude, witness packaging, and the transpose witness -/

/-- The two-coordinate amplitude of a product vector. -/
def bellAmp (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (u : Fin m → ℂ) (v : Fin n → ℂ) : ℂ :=
  star (u (pad m hm 0)) * v (pad n hn 0) + star (u (pad m hm 1)) * v (pad n hn 1)

/-- The exact quadratic value of the witness on a product vector. -/
theorem bellW_quad_eq (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (u : Fin m → ℂ) (v : Fin n → ℂ) :
    star (prodVec u v) ⬝ᵥ Matrix.mulVec (bellW m n hm hn) (prodVec u v)
      = ((((1 : ℝ) / 2) * ((bellAmp m n hm hn u v).re * (bellAmp m n hm hn u v).re +
          (bellAmp m n hm hn u v).im * (bellAmp m n hm hn u v).im) : ℝ) : ℂ) := by
  set c : Idx m n → ℂ := prodVec u v with hc
  have hstar : star c = fun x => star (c x) := by
    funext x
    simp
  have h1 : dotProduct (fun x => star (c x))
      (Matrix.mulVec (Matrix.single (bIdx m n hm hn 0 0) (bIdx m n hm hn 0 0) 1) c)
      = star (c (bIdx m n hm hn 0 0)) * c (bIdx m n hm hn 0 0) := by
    simpa [dotProduct] using dotquad_single c (bIdx m n hm hn 0 0) (bIdx m n hm hn 0 0)
  have h2 : dotProduct (fun x => star (c x))
      (Matrix.mulVec (Matrix.single (bIdx m n hm hn 1 1) (bIdx m n hm hn 1 1) 1) c)
      = star (c (bIdx m n hm hn 1 1)) * c (bIdx m n hm hn 1 1) := by
    simpa [dotProduct] using dotquad_single c (bIdx m n hm hn 1 1) (bIdx m n hm hn 1 1)
  have h3 : dotProduct (fun x => star (c x))
      (Matrix.mulVec (Matrix.single (bIdx m n hm hn 0 1) (bIdx m n hm hn 1 0) 1) c)
      = star (c (bIdx m n hm hn 0 1)) * c (bIdx m n hm hn 1 0) := by
    simpa [dotProduct] using dotquad_single c (bIdx m n hm hn 0 1) (bIdx m n hm hn 1 0)
  have h4 : dotProduct (fun x => star (c x))
      (Matrix.mulVec (Matrix.single (bIdx m n hm hn 1 0) (bIdx m n hm hn 0 1) 1) c)
      = star (c (bIdx m n hm hn 1 0)) * c (bIdx m n hm hn 0 1) := by
    simpa [dotProduct] using dotquad_single c (bIdx m n hm hn 1 0) (bIdx m n hm hn 0 1)
  rw [hstar, bellW, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    dotProduct_smul, dotProduct_add, dotProduct_add, dotProduct_add, h1, h2, h3, h4]
  set A : ℂ := bellAmp m n hm hn u v with hA
  have hq : star (c (bIdx m n hm hn 0 0)) * c (bIdx m n hm hn 0 0)
      + star (c (bIdx m n hm hn 1 1)) * c (bIdx m n hm hn 1 1)
      + star (c (bIdx m n hm hn 0 1)) * c (bIdx m n hm hn 1 0)
      + star (c (bIdx m n hm hn 1 0)) * c (bIdx m n hm hn 0 1)
      = A * star A := by
    simp only [hc, prodVec, star_mul, star_add, star_star, bIdx, hA, bellAmp]
    ring
  rw [hq]
  have hnorm : A * star A = ((A.re * A.re + A.im * A.im : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [hnorm]
  have hcast : ((((1 : ℝ) / 2) : ℂ) • (((A.re * A.re + A.im * A.im : ℝ)) : ℂ))
      = ((((1 : ℝ) / 2) * (A.re * A.re + A.im * A.im) : ℝ) : ℂ) := by
    rw [smul_eq_mul]
    push_cast
    ring
  rw [hcast]

/-- Complex block positivity of the padded witness in the Defs interface form. -/
theorem bellW_block_positive (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (u : Fin m → ℂ) (v : Fin n → ℂ) :
    0 ≤ star (prodVec u v) ⬝ᵥ Matrix.mulVec (bellW m n hm hn) (prodVec u v) := by
  rw [bellW_quad_eq]
  refine RCLike.nonneg_iff.mpr ⟨?_, by simp [Complex.ofReal_im]⟩
  change (0 : ℝ) ≤ (1 / 2) * ((bellAmp m n hm hn u v).re * (bellAmp m n hm hn u v).re +
    (bellAmp m n hm hn u v).im * (bellAmp m n hm hn u v).im)
  nlinarith [sq_nonneg (bellAmp m n hm hn u v).re, sq_nonneg (bellAmp m n hm hn u v).im]

/-- The padded witness is block positive and has trace one. -/
theorem bellW_witness (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Witness (bellW m n hm hn) :=
  ⟨⟨bellW_hermitian m n hm hn, bellW_block_positive m n hm hn⟩, bellW_trace m n hm hn⟩

/-! ## The block projections are Hermitian -/

theorem bellPpos_transpose (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix.transpose (bellPpos m n hm hn) = bellPpos m n hm hn := by
  simp [bellPpos, add_comm, add_left_comm, add_assoc]

theorem bellPpos_entries_real (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (x y : Idx m n) :
    star (bellPpos m n hm hn x y) = bellPpos m n hm hn x y := by
  have hhalf : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [show (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num]
    simp
  simp only [bellPpos, Matrix.smul_apply, Matrix.add_apply, Matrix.single, Matrix.of_apply,
    smul_eq_mul]
  split_ifs <;> simp [hhalf, star_add, star_mul] <;> ring

theorem bellPpos_hermitian (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix.conjTranspose (bellPpos m n hm hn) = bellPpos m n hm hn := by
  have hT := bellPpos_transpose m n hm hn
  ext x y
  simp only [Matrix.conjTranspose_apply]
  have hxy : bellPpos m n hm hn y x = bellPpos m n hm hn x y := by
    have h1 : bellPpos m n hm hn y x = Matrix.transpose (bellPpos m n hm hn) x y :=
      (Matrix.transpose_apply (M := bellPpos m n hm hn) x y).symm
    rw [h1, hT]
  rw [hxy, bellPpos_entries_real]

set_option maxHeartbeats 1200000 in
/-- Action of the positive block projection on an arbitrary vector. -/
theorem bellPpos_mulVec_apply (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (v : Idx m n → ℂ) :
    Matrix.mulVec (bellPpos m n hm hn) v =
      (v (bIdx m n hm hn 0 0)) • bVec m n hm hn 0 0
        + (v (bIdx m n hm hn 1 1)) • bVec m n hm hn 1 1
        + (((1 : ℝ) / 2 : ℂ) * (v (bIdx m n hm hn 0 1) + v (bIdx m n hm hn 1 0))) •
            (bVec m n hm hn 0 1 + bVec m n hm hn 1 0) := by
  funext x
  simp [bellPpos, bVec, Matrix.add_mulVec, Matrix.single_mulVec,
    Function.update_apply]
  split_ifs <;> ring

set_option maxHeartbeats 1200000 in
/-- Action of the negative block projection on an arbitrary vector. -/
theorem bellPneg_mulVec_apply (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (v : Idx m n → ℂ) :
    Matrix.mulVec (bellPneg m n hm hn) v =
      (((1 : ℝ) / 2 : ℂ) * (v (bIdx m n hm hn 0 1) - v (bIdx m n hm hn 1 0))) •
        (bVec m n hm hn 0 1 - bVec m n hm hn 1 0) := by
  funext x
  simp [bellPneg, bVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.single_mulVec,
    Matrix.sub_mulVec, Function.update_apply]
  split_ifs <;> ring

/-! ## The symmetric projection and sharpness -/

theorem bellPpos_mul_self (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    bellPpos m n hm hn * bellPpos m n hm hn = bellPpos m n hm hn := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, bellPpos_mulVec_apply, bellPpos_mulVec_apply]
  simp [Pi.add_apply, Pi.smul_apply, bVec, bIdx_inj]
  congr 2 <;> ring

theorem bellW_mul_Ppos (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    bellW m n hm hn * bellPpos m n hm hn =
      (((1 : ℝ) / 2) : ℂ) • bellPpos m n hm hn := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, bellPpos_mulVec_apply,
    Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, bellW_mulVec_00, bellW_mulVec_11, bellW_mulVec_sum]
  simp only [smul_add, smul_smul, mul_comm]

private theorem pt_entry (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (a b c d : Fin 2)
    (i j : Idx m n) :
    Matrix.single (bIdx m n hm hn a b) (bIdx m n hm hn c d) (1 : ℂ)
      (i.1, j.2) (j.1, i.2) = bVec m n hm hn a d i * star (bVec m n hm hn c b j) := by
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  by_cases h₁ : i = pad m hm a <;> by_cases h₂ : k = pad n hn d <;>
    by_cases h₃ : j = pad m hm c <;> by_cases h₄ : l = pad n hn b <;>
    simp [Matrix.single, bIdx, bVec, h₁, h₂, h₃, h₄, Ne.symm, eq_comm]

/-- Transposition of the second subsystem recovers a positive rank-one matrix. -/
theorem bellW_pt_psd (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (pt (bellW m n hm hn)).PosSemidef := by
  let v := bVec m n hm hn 0 0 + bVec m n hm hn 1 1
  have he : pt (bellW m n hm hn) =
      (((1 : ℝ) / 2) : ℂ) • Matrix.vecMulVec v (star v) := by
    ext i j
    simp only [pt, bellW, Matrix.smul_apply, Matrix.add_apply, pt_entry, v,
      Matrix.vecMulVec_apply, Pi.add_apply, Pi.star_apply, star_add, smul_eq_mul]
    ring
  rw [he]
  exact (Matrix.posSemidef_vecMulVec_self_star v).smul
    (Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩)

theorem bell_sharpness {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ W Q : Mat m n, Witness W ∧ RankThree Q ∧ (W * Q).trace = (3 : ℂ) / 2 ∧
      (pt W).PosSemidef := by
  refine ⟨bellW m n hm hn, bellPpos m n hm hn, bellW_witness m n hm hn,
    ⟨bellPpos_hermitian m n hm hn, bellPpos_mul_self m n hm hn, bellPpos_trace m n hm hn⟩,
    ?_, bellW_pt_psd m n hm hn⟩
  rw [bellW_mul_Ppos, Matrix.trace_smul, bellPpos_trace, smul_eq_mul]
  norm_num

#print axioms bell_sharpness

end

end RankThreeEndpoint
