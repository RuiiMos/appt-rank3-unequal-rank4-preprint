import RankThreeEndpoint.Defs
import Mathlib.Analysis.Matrix.Order
import Mathlib.Order.Interval.Finset.Fin

noncomputable section
open scoped ComplexOrder Kronecker MatrixOrder
open Matrix
namespace RankThreeEndpoint
variable {m n : ℕ}

theorem separable_pt {X : Mat m n} (hx : Separable X) : (pt X).PosSemidef := by
  obtain ⟨r, p, a, b, hp, _, h⟩ := hx
  have he : pt X = ∑ k, (p k : ℂ) • (a k ⊗ₖ (b k)ᵀ) := by
    ext i j
    simp only [pt, h, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
      transpose_apply, smul_eq_mul]
  rw [he]
  apply (Matrix.PosSemidef.addSubmonoid (Idx m n) ℂ).sum_mem
  intro k _
  apply Matrix.PosSemidef.mem_addSubmonoid.mpr
  exact ((hp k).2.1.1.kronecker (hp k).2.2.1.transpose).smul
    (Complex.nonneg_iff.mpr ⟨(hp k).1, rfl⟩)

theorem absSep_ppt {X : Mat m n} (hx : AbsSep X) : AbsPPT X :=
  fun U => separable_pt (hx U)

theorem pt_trace (X Y : Mat m n) : (pt X * pt Y).trace = (X * Y).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, pt]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_comm (f := fun a j => ∑ b, X (i,a) (j,b) * Y (j,b) (i,a))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

theorem psd_trace_product {X Y : Mat m n} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ (X*Y).trace := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy.nonneg
  rw [hC, Matrix.trace_mul_cycle', ← Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
  exact (hx.mul_mul_conjTranspose_same C).trace_nonneg

open Polynomial in
theorem rankThree_charpoly {Q : Mat m n} (hq : RankThree Q) :
    Q.charpoly = (X - 1)^3 * X^(Fintype.card (Idx m n) - 3) := by
  classical
  let v : Idx m n → ℂ := RCLike.ofReal ∘ hq.1.eigenvalues
  have he : diagonal v * diagonal v = diagonal v := by
    change diagonal (RCLike.ofReal ∘ hq.1.eigenvalues) *
      diagonal (RCLike.ofReal ∘ hq.1.eigenvalues) = diagonal (RCLike.ofReal ∘ hq.1.eigenvalues)
    rw [← hq.1.conjStarAlgAut_star_eigenvectorUnitary, ← map_mul]
    exact congrArg (Unitary.conjStarAlgAut ℂ _ (star hq.1.eigenvectorUnitary)) hq.2.1
  rw [diagonal_mul_diagonal] at he
  have h01 : ∀ i, v i = 1 ∨ v i = 0 := by
    intro i
    have hi : v i * v i = v i := congrFun (diagonal_injective he) i
    have hf : (v i - 1) * v i = 0 := by rw [sub_mul, one_mul, hi, sub_self]
    exact (mul_eq_zero.mp hf).imp_left sub_eq_zero.mp
  have hcard : (Finset.univ.filter fun i => v i = 1).card = 3 := by
    have htr : ∑ i, v i = 3 := hq.1.trace_eq_sum_eigenvalues.symm.trans hq.2.2
    have hi : ∀ i, v i = if v i = 1 then 1 else 0 := by
      intro i
      rcases h01 i with hi|hi <;> simp [hi]
    have H : (∑ i, if v i = 1 then (1 : ℂ) else 0) = 3 :=
      (Finset.sum_congr rfl fun i _ => (hi i).symm).trans htr
    rw [Finset.sum_boole] at H
    exact_mod_cast H
  have hrest : (Finset.univ.filter fun i => ¬ v i = 1).card = Fintype.card (Idx m n) - 3 := by
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => v i = 1)
    rw [hcard, Finset.card_univ] at hc
    omega
  rw [hq.1.charpoly_eq]
  change (∏ i, (X - C (v i))) = _
  have hi : ∀ i, X - C (v i) = if v i = 1 then X - 1 else X := by
    intro i
    rcases h01 i with hi|hi <;> simp [hi]
  simp only [hi, Finset.prod_ite, Finset.prod_const, hcard, hrest]

theorem rankThree_conjugate {Q P : Mat m n} (hq : RankThree Q) (hp : RankThree P) :
    ∃ U : Matrix.unitaryGroup (Idx m n) ℂ, orbit Q U = P := by
  have he := (hq.1.eigenvalues_eq_eigenvalues_iff hp.1).mpr
    ((rankThree_charpoly hq).trans (rankThree_charpoly hp).symm)
  refine ⟨hp.1.eigenvectorUnitary * star hq.1.eigenvectorUnitary, ?_⟩
  change Unitary.conjStarAlgAut ℂ _ (hp.1.eigenvectorUnitary * star hq.1.eigenvectorUnitary) Q = P
  rw [Unitary.conjStarAlgAut_mul_apply,
    hq.1.conjStarAlgAut_star_eigenvectorUnitary, he]
  exact hp.1.spectral_theorem.symm

theorem orbit_rho (Q : Mat m n) (t : ℝ) (U : Matrix.unitaryGroup (Idx m n) ℂ) :
    orbit (rho Q t) U = rho (orbit Q U) t := by
  have hu : U.val * star U.val = 1 := U.property.2
  simp only [rho, orbit, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_one, hu]

theorem ppt_bound_of_bell {Q : Mat m n} {t : ℝ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hq : RankThree Q) (ht : t ≤ 1) (hp : AbsPPT (rho Q t))
    (bell : ∃ W P : Mat m n, Witness W ∧ RankThree P ∧
      (W * P).trace = (3 : ℂ) / 2 ∧ (pt W).PosSemidef) : t ≤ 2/3 := by
  obtain ⟨W,P,hW,hP,hWP,hw⟩ := bell
  obtain ⟨U,hU⟩ := rankThree_conjugate hq hP
  have h := hp U
  rw [orbit_rho, hU] at h
  have hz := psd_trace_product hw h
  rw [pt_trace, rho, Matrix.mul_smul, mul_sub, mul_one, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, hWP, hW.2, smul_eq_mul,
    smul_eq_mul] at hz
  have he : 0 ≤ ((m : ℝ) * n - 3*t)⁻¹ * (1-t*(3/2)) := by
    have hh : (0 : ℂ) ≤ (((((m : ℝ) * n - 3*t)⁻¹ * (1-t*(3/2))) : ℝ) : ℂ) := by
      push_cast
      exact hz
    exact (Complex.nonneg_iff.mp hh).1
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (m : ℝ) * n - 3*t := by nlinarith
  have := nonneg_of_mul_nonneg_right he (inv_pos.mpr hd)
  linarith

#print axioms absSep_ppt
#print axioms rankThree_conjugate
#print axioms ppt_bound_of_bell

section Fan

theorem weighted_fan {N : ℕ} (hN : 3 < N) {f p : Fin N → ℝ} (hf : Antitone f)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hs : ∑ i, p i = 3) :
    ∑ i, f i * p i ≤ ∑ i, if i.val < 3 then f i else 0 := by
  let k : Fin N := ⟨3,hN⟩
  let w := fun i : Fin N => if i.val < 3 then (1 : ℝ) else 0
  have hw : ∑ i, w i = 3 := by
    have h : (Finset.univ.filter fun i : Fin N => i.val < 3) = Finset.Iio k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      rfl
    unfold w
    rw [Finset.sum_boole, h, Fin.card_Iio]
    norm_num [k]
  have hi : ∀ i, f i * p i - f k * p i ≤ (if i.val < 3 then f i else 0) - f k * w i := by
    intro i
    unfold w
    by_cases h : i.val < 3
    · simp only [h, ↓reduceIte]
      have ha := hf (show i ≤ k from le_of_lt h)
      nlinarith [(hp i).2]
    · simp only [h, ↓reduceIte]
      have ha := hf (show k ≤ i from le_of_not_gt h)
      nlinarith [(hp i).1]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hs, hw] at hh
  linarith only [hh]

theorem rankThree_orbit {Q : Mat m n} (hq : RankThree Q)
    (U : Matrix.unitaryGroup (Idx m n) ℂ) : RankThree (orbit Q U) := by
  have hu : star U.val * U.val = 1 := U.property.1
  unfold RankThree orbit
  refine ⟨?_,?_,?_⟩
  · change star (U.val * Q * star U.val) = U.val * Q * star U.val
    have he : star Q = Q := hq.1
    rw [star_mul, star_mul, star_star, he, ← mul_assoc]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U.val) U.val, hu, Matrix.one_mul,
        ← Matrix.mul_assoc Q Q, hq.2.1]
  · rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul]
    exact hq.2.2

theorem rankThree_diagonal {Q : Mat m n} (hq : RankThree Q) (i : Idx m n) :
    0 ≤ (Q i i).re ∧ (Q i i).re ≤ 1 := by
  have h1 := Matrix.posSemidef_conjTranspose_mul_self Q
  have h2 := Matrix.posSemidef_conjTranspose_mul_self (1-Q)
  have herm : Qᴴ = Q := hq.1
  have idem : Q*Q = Q := hq.2.1
  rw [herm, idem] at h1
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, herm, sub_mul, one_mul,
      mul_sub, mul_one, idem, sub_self, sub_zero] at h2
  have H := (Complex.nonneg_iff.mp (h2.diag_nonneg (i := i))).1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
    sub_nonneg] at H
  exact ⟨(Complex.nonneg_iff.mp h1.diag_nonneg).1, H⟩

theorem projector_trace_le_kyFan3 {Q W : Mat m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hq : RankThree Q) (hw : W.IsHermitian) : (W * Q).trace.re ≤ kyFan3 W hw := by
  let U := hw.eigenvectorUnitary
  let P := orbit Q (star U)
  have hp : RankThree P := rankThree_orbit hq (star U)
  let e : Fin (Fintype.card (Idx m n)) ≃ Idx m n :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let p := fun i => (P (e i) (e i)).re
  have hN : 3 < Fintype.card (Idx m n) := by
    simp only [Idx, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  have hs : ∑ i, p i = 3 := by
    unfold p
    rw [← Complex.re_sum, Equiv.sum_comp e (fun i => P i i)]
    change P.trace.re = 3
    rw [hp.2.2]
    norm_num
  have hz := weighted_fan (p := p) hN hw.eigenvalues₀_antitone
    (fun i => rankThree_diagonal hp (e i)) hs
  apply le_trans (le_of_eq _) hz
  let D := Matrix.diagonal (RCLike.ofReal ∘ hw.eigenvalues : Idx m n → ℂ)
  have ht : (W*Q).trace = (D*P).trace := by
    have he : W = U.val * D * star U.val := hw.spectral_theorem
    have hp0 : P = star U.val * Q * U.val := by
      simp [P, orbit]
    calc
      _ = (U.val * D * star U.val * Q).trace := congrArg (fun M => (M * Q).trace) he
      _ = (D*P).trace := by
        rw [hp0, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U.val]
        simp only [Matrix.mul_assoc]
  rw [ht]
  change (∑ i, (D*P) i i).re = _
  rw [← Equiv.sum_comp e (fun i => (D*P) i i), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [D, p, Matrix.diagonal_mul, IsHermitian.eigenvalues, e, Complex.mul_re]

#print axioms projector_trace_le_kyFan3
end Fan

section Block
open scoped MatrixOrder

theorem complex_dot_bound {n : ℕ} (x y : Fin n → ℂ) :
    ‖star x ⬝ᵥ y‖ ^ 2 ≤ (star x ⬝ᵥ x).re * (star y ⬝ᵥ y).re := by
  have he : ∀ z : Fin n → ℂ, (star z ⬝ᵥ z).re = ∑ i, ‖z i‖ ^ 2 := by
    intro z
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [he, he]
  have hl : ‖star x ⬝ᵥ y‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    simpa only [dotProduct, Pi.star_apply, norm_mul, norm_star] using
      (norm_sum_le (Finset.univ : Finset (Fin n)) fun i => star (x i) * y i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖x i‖) (fun i => ‖y i‖))

theorem psd_dot_bound {A : Local m} (ha : A.PosSemidef) (x y : Fin m → ℂ) :
    ‖star x ⬝ᵥ A *ᵥ y‖ ^ 2 ≤ (star x ⬝ᵥ A *ᵥ x).re * (star y ⬝ᵥ A *ᵥ y).re := by
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [hC, Matrix.star_eq_conjTranspose]
  simpa only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec] using
    complex_dot_bound (C *ᵥ x) (C *ᵥ y)

def rowEmbed (x : Fin m → ℂ) (n : ℕ) : Matrix (Idx m n) (Fin n) ℂ :=
  fun i j => if i.2 = j then x i.1 else 0

def colEmbed (z : Fin n → ℂ) (m : ℕ) : Matrix (Idx m n) (Fin m) ℂ :=
  fun i j => if i.1 = j then z i.2 else 0

theorem rowEmbed_mul (x : Fin m → ℂ) (z : Fin n → ℂ) :
    rowEmbed x n *ᵥ z = prodVec x z := by
  ext i
  simp [rowEmbed, mulVec, dotProduct, prodVec, ite_mul]

theorem colEmbed_mul (x : Fin m → ℂ) (z : Fin n → ℂ) :
    colEmbed z m *ᵥ x = prodVec x z := by
  ext i
  simp [colEmbed, mulVec, dotProduct, prodVec, mul_comm]

def blockXY (W : Mat m n) (x y : Fin m → ℂ) : Local n :=
  (rowEmbed x n)ᴴ * W * rowEmbed y n

theorem blockXY_eval (W : Mat m n) (x y : Fin m → ℂ) (z : Fin n → ℂ) :
    star z ⬝ᵥ blockXY W x y *ᵥ z = star (prodVec x z) ⬝ᵥ W *ᵥ prodVec y z := by
  rw [blockXY, ← rowEmbed_mul x, ← rowEmbed_mul y, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, mulVec_mulVec]

theorem col_eval (W : Mat m n) (x y : Fin m → ℂ) (z : Fin n → ℂ) :
    star x ⬝ᵥ ((colEmbed z m)ᴴ * W * colEmbed z m) *ᵥ y =
      star (prodVec x z) ⬝ᵥ W *ᵥ prodVec y z := by
  rw [← colEmbed_mul x, ← colEmbed_mul y, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, mulVec_mulVec]

theorem bp_block_cauchy {W : Mat m n} (hw : BlockPositive W)
    (x y : Fin m → ℂ) (z : Fin n → ℂ) :
    ‖star z ⬝ᵥ blockXY W x y *ᵥ z‖ ^ 2 ≤
      (star z ⬝ᵥ blockXY W x x *ᵥ z).re * (star z ⬝ᵥ blockXY W y y *ᵥ z).re := by
  have h : ((colEmbed z m)ᴴ * W * colEmbed z m).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_conjTranspose_mul_mul _ hw.1)
    intro a
    rw [col_eval]
    exact hw.2 a z
  simpa only [col_eval, blockXY_eval] using psd_dot_bound h x y

theorem unitary_diagonal_sum (A : Local n) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ∑ i, (star (U.val.col i) ⬝ᵥ A *ᵥ U.val.col i).re = A.trace.re := by
  have he : ∀ i, star (U.val.col i) ⬝ᵥ A *ᵥ U.val.col i = (U.valᴴ * A * U.val) i i := by
    intro i
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply, col, Matrix.transpose_apply,
      Matrix.mulVec]
  simp only [he, ← Complex.re_sum]
  change (U.valᴴ * A * U.val).trace.re = _
  have hu : U.val * U.valᴴ = 1 := U.property.2
  rw [Matrix.trace_mul_cycle, hu, one_mul]

/-- Trace-dual estimate in arbitrary common unitary eigenbases. -/
theorem bp_trace_norm_diagonal {W : Mat m n} (hw : BlockPositive W) (x y : Fin m → ℂ)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (∑ i, ‖star (U.val.col i) ⬝ᵥ blockXY W x y *ᵥ U.val.col i‖)^2 ≤
      (blockXY W x x).trace.re * (blockXY W y y).trace.re := by
  rw [← unitary_diagonal_sum (blockXY W x x) U, ← unitary_diagonal_sum (blockXY W y y) U]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    rw [blockXY_eval]
    exact (Complex.nonneg_iff.mp (hw.2 _ _)).1
  · intro i _
    rw [blockXY_eval]
    exact (Complex.nonneg_iff.mp (hw.2 _ _)).1
  · exact fun i _ => bp_block_cauchy hw x y (U.val.col i)

#print axioms bp_trace_norm_diagonal
end Block

section Frobenius
open Matrix
variable {n : ℕ}

theorem real_diag_square (z : Fin n → ℂ) :
    ∑ i, (2*(z i).re)^2 ≤ 2*((∑ i, ‖z i‖)^2 + ((∑ i, z i)^2).re) := by
  have h : ∀ i j, 0 ≤ ‖z i‖ * ‖z j‖ + (z i*z j).re := by
    intro i j
    rw [← norm_mul]
    linarith [Complex.abs_re_le_norm (z i*z j), neg_le_abs (z i*z j).re]
  have he : ∀ i, (2*(z i).re)^2 = 2 * (‖z i‖ * ‖z i‖ + (z i*z i).re) := by
    intro i
    rw [← sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re]
    ring
  simp only [he, ← Finset.mul_sum]
  rw [sq, sq, Finset.sum_mul, Finset.sum_mul, Complex.re_sum, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  exact Finset.single_le_sum (f := fun j => ‖z i‖ * ‖z j‖ + (z i*z j).re)
    (fun j _ => h i j) (Finset.mem_univ i)

theorem unitary_column_eval (A : Local n) (U : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    star (U.val.col i) ⬝ᵥ A *ᵥ U.val.col i = (U.valᴴ * A * U.val) i i := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply, col,
    Matrix.transpose_apply, Matrix.mulVec]

theorem hermitian_part_bound (A : Local n) (b : ℝ)
    (hb : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
      (∑ i, ‖star (U.val.col i) ⬝ᵥ A *ᵥ U.val.col i‖)^2 ≤ b) :
    ((A+Aᴴ)*(A+Aᴴ)).trace.re ≤ 2*(b+(A.trace^2).re) := by
  let H := A + Aᴴ
  have hh : H.IsHermitian := by
    change (A+Aᴴ)ᴴ = A+Aᴴ
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  let U := hh.eigenvectorUnitary
  let P := U.valᴴ * A * U.val
  have hU : U.val * U.valᴴ = 1 := U.property.2
  have htr : P.trace = A.trace := by
    unfold P
    rw [Matrix.trace_mul_cycle, hU, one_mul]
  have h1 : U.valᴴ * H * U.val = P + Pᴴ := by
    simp only [P,H,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,mul_add,add_mul,
      Matrix.mul_assoc]
  have h2 : P + Pᴴ = diagonal (RCLike.ofReal ∘ hh.eigenvalues) := by
    rw [← h1]
    simpa only [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using hh.conjStarAlgAut_star_eigenvectorUnitary
  have h3 : (H*H).trace = ((P + Pᴴ)*(P + Pᴴ)).trace := by
    rw [← h1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.val U.valᴴ, hU, Matrix.one_mul, Matrix.trace_mul_cycle',
      Matrix.mul_assoc H, ← Matrix.mul_assoc U.val U.valᴴ, hU, Matrix.one_mul]
  let z := fun i => P i i
  have hz : (∑ i, ‖z i‖)^2 ≤ b := by
    simpa only [z,P,unitary_column_eval] using hb U
  have hdiag : ∀ i, (P+Pᴴ) i i = ((2*(z i).re : ℝ) : ℂ) := by
    intro i
    apply Complex.ext <;> simp [z]; ring
  have h4 : (H*H).trace.re = ∑ i, (2*(z i).re)^2 := by
    rw [h3, h2, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hd := hdiag i
    rw [h2, Matrix.diagonal_apply_eq] at hd
    rw [hd, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  change (H*H).trace.re ≤ _
  have hs : ∑ i, z i = A.trace := htr
  rw [h4, ← hs]
  exact (real_diag_square z).trans (by linarith)

theorem frobenius_via_diagonal (A : Local n) (b : ℝ)
    (hb : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
      (∑ i, ‖star (U.val.col i) ⬝ᵥ A *ᵥ U.val.col i‖)^2 ≤ b) :
    (A*Aᴴ).trace.re ≤ b := by
  have hh := hermitian_part_bound A b hb
  have hk := hermitian_part_bound (Complex.I • A) b (by
    intro U
    simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul,
      Complex.norm_I, one_mul] using hb U)
  have hi : (Complex.I • A + (Complex.I • A)ᴴ) = Complex.I • (A-Aᴴ) := by
    simp [Matrix.conjTranspose_smul, sub_eq_add_neg]
  have he : ((A+Aᴴ)*(A+Aᴴ)).trace +
      ((Complex.I • A + (Complex.I • A)ᴴ)*(Complex.I • A + (Complex.I • A)ᴴ)).trace =
      4*(A*Aᴴ).trace := by
    rw [hi, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
      Matrix.trace_smul, smul_eq_mul]
    simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.trace_add, Matrix.trace_sub]
    rw [Matrix.trace_mul_comm Aᴴ A]
    ring
  have h1 := congrArg Complex.re he
  have h2 : ((Complex.I • A).trace^2).re = -(A.trace^2).re := by
    rw [Matrix.trace_smul, smul_eq_mul, mul_pow, Complex.I_sq, neg_one_mul, Complex.neg_re]
  rw [h2] at hk
  norm_num [Complex.mul_re] at h1 hk hh
  linarith

theorem bp_block_frobenius {m : ℕ} {W : Mat m n} (hw : BlockPositive W) (x y : Fin m → ℂ) :
    (blockXY W x y * (blockXY W x y)ᴴ).trace.re ≤
      (blockXY W x x).trace.re * (blockXY W y y).trace.re :=
  frobenius_via_diagonal _ _ (bp_trace_norm_diagonal hw x y)

#print axioms bp_block_frobenius
end Frobenius

section Marginal
open Matrix
variable {n : ℕ}

def embedBasis (n : ℕ) (i : Fin m) := rowEmbed (Pi.single i (1 : ℂ)) n

theorem embed_resolution : (∑ i : Fin m, embedBasis n i * (embedBasis n i)ᴴ) =
    (1 : Mat m n) := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, embedBasis,
    rowEmbed, Pi.single_apply, Matrix.one_apply, ite_mul]
  by_cases hi : i = j <;> by_cases ha : a = b <;> simp [*, eq_comm]

theorem sum_trace_blocks (A : Mat m n) :
    ∑ i : Fin m, ((embedBasis n i)ᴴ * A * embedBasis n i).trace = A.trace := by
  simp_rw [Matrix.trace_mul_cycle (embedBasis n _)ᴴ A (embedBasis n _)]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, embed_resolution, Matrix.one_mul]

theorem bp_marginal_nonneg {W : Mat m n} (hw : BlockPositive W) (x : Fin m → ℂ) :
    (blockXY (W*W) x x).trace.re ≤ (blockXY W x x).trace.re * W.trace.re := by
  let e : Fin m → Fin m → ℂ := fun i => Pi.single i 1
  have he : ∀ i, blockXY W x (e i) * (blockXY W x (e i))ᴴ =
      (rowEmbed x n)ᴴ * W * (embedBasis n i * (embedBasis n i)ᴴ) * W * rowEmbed x n := by
    intro i
    have h : Wᴴ = W := hw.1
    simp only [blockXY, embedBasis, e, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, h, Matrix.mul_assoc]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => bp_block_frobenius hw x (e i)
  have ht : ∑ i, (blockXY W (e i) (e i)).trace = W.trace := sum_trace_blocks W
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Complex.re_sum, ht] at hs
  simp only [he, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
    embed_resolution, Matrix.mul_one] at hs
  unfold blockXY at *
  simpa only [Matrix.mul_assoc] using hs

theorem bp_hs {W : Mat m n} (hw : BlockPositive W) : (W*W).trace.re ≤ W.trace.re^2 := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    bp_marginal_nonneg hw (Pi.single i (1 : ℂ))
  have ht : ∀ A : Mat m n,
      (∑ i : Fin m, (blockXY A (Pi.single i 1) (Pi.single i 1)).trace) = A.trace :=
    fun A => sum_trace_blocks A
  rw [← Complex.re_sum, ← Finset.sum_mul, ← Complex.re_sum, ht, ht] at hs
  simpa only [sq] using hs

theorem deficit_nonneg {W : Mat m n} (hw : Witness W) : 0 ≤ deficit W := by
  have h := bp_hs hw.1
  rw [hw.2, Complex.one_re, one_pow] at h
  exact sub_nonneg.mpr h

#print axioms bp_marginal_nonneg
#print axioms bp_hs
#print axioms deficit_nonneg
end Marginal

section Defects
open Matrix
variable {n : ℕ}

def swapSides (W : Mat m n) : Mat n m :=
  W.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem swapSides_trace (W : Mat m n) : (swapSides W).trace = W.trace :=
  Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin m)) fun i => W i i

theorem swapSides_witness {W : Mat m n} (hw : Witness W) : Witness (swapSides W) := by
  refine ⟨⟨hw.1.1.submatrix _, ?_⟩, (swapSides_trace W).trans hw.2⟩
  intro x y
  let e := Equiv.prodComm (Fin n) (Fin m)
  have hx : prodVec x y = prodVec y x ∘ e := by funext i; exact mul_comm _ _
  change 0 ≤ star (prodVec x y) ⬝ᵥ W.submatrix e e *ᵥ prodVec x y
  rw [hx, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  change 0 ≤ (star (prodVec y x) ∘ e) ⬝ᵥ ((W *ᵥ prodVec y x) ∘ e)
  rw [comp_equiv_dotProduct_comp_equiv]
  exact hw.1.2 y x

def marginalA (W : Mat m n) : Local m :=
  ∑ i : Fin n, (colEmbed (Pi.single i 1) m)ᴴ * W * (colEmbed (Pi.single i 1) m)

def defectA (W : Mat m n) : Local m := marginalA (W-W*W)

def defectB (W : Mat m n) : Local n := defectA (swapSides W)

theorem marginalA_eval (W : Mat m n) (x : Fin m → ℂ) :
    star x ⬝ᵥ marginalA W *ᵥ x = (blockXY W x x).trace := by
  unfold marginalA
  rw [Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [col_eval, ← blockXY_eval, Matrix.mulVec_single_one]
  simp

theorem marginalA_trace (W : Mat m n) : (marginalA W).trace = W.trace := by
  calc
    _ = ∑ i : Fin m, (blockXY W (Pi.single i 1) (Pi.single i 1)).trace := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← marginalA_eval, Matrix.mulVec_single_one]
      simp
    _ = W.trace := sum_trace_blocks W

theorem defectA_trace {W : Mat m n} (hw : Witness W) : (defectA W).trace.re = deficit W := by
  rw [defectA, marginalA_trace, Matrix.trace_sub, hw.2, Complex.sub_re, Complex.one_re]
  rfl

theorem defectB_trace {W : Mat m n} (hw : Witness W) : (defectB W).trace.re = deficit W := by
  rw [defectB, defectA_trace (swapSides_witness hw)]
  have he : swapSides W * swapSides W = swapSides (W*W) :=
    Matrix.submatrix_mul_equiv W W _ (Equiv.prodComm _ _) _
  rw [deficit, he, swapSides_trace]
  rfl

theorem defectA_psd {W : Mat m n} (hw : Witness W) : (defectA W).PosSemidef := by
  have hherm : (defectA W).IsHermitian := by
    have he : Wᴴ = W := hw.1.1
    change (defectA W)ᴴ = defectA W
    simp only [defectA, marginalA, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sub, he, Matrix.mul_assoc]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm
  intro x
  apply Complex.nonneg_iff.mpr
  constructor
  · have h := bp_marginal_nonneg hw.1 x
    rw [hw.2, Complex.one_re, mul_one] at h
    rw [defectA, marginalA_eval]
    simp only [blockXY, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, sub_nonneg]
    exact h
  · have h := congrArg Complex.im (hherm.star_dotProduct_mulVec_comm x x)
    rw [Complex.star_def, Complex.conj_im] at h
    linarith

theorem defectB_psd {W : Mat m n} (hw : Witness W) : (defectB W).PosSemidef :=
  defectA_psd (swapSides_witness hw)

#print axioms defectA_trace
#print axioms defectB_trace
#print axioms defectA_psd
#print axioms defectB_psd
end Defects

section Compression
open Matrix
variable {n : ℕ}

def blockAt (W : Mat m n) (i j : Fin m) : Local n :=
  (embedBasis n i)ᴴ * W * embedBasis n j

def rowLoss (W : Mat m n) (i j : Fin m) : ℝ :=
  (blockAt W i i).trace.re * (blockAt W j j).trace.re -
    (blockAt W i j * blockAt W j i).trace.re

theorem rowLoss_nonneg {W : Mat m n} (hw : BlockPositive W) (i j : Fin m) :
    0 ≤ rowLoss W i j := by
  have h : (blockAt W i j)ᴴ = blockAt W j i := by
    have he : Wᴴ = W := hw.1
    simp only [blockAt, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      he, Matrix.mul_assoc]
  unfold rowLoss
  rw [← h, sub_nonneg]
  exact bp_block_frobenius hw (Pi.single i 1) (Pi.single j 1)

def rowProjection (n : ℕ) (s : Finset (Fin m)) : Mat m n :=
  ∑ i ∈ s, embedBasis n i * (embedBasis n i)ᴴ

set_option maxHeartbeats 500000 in
theorem sum_rowLoss (W : Mat m n) (s : Finset (Fin m)) :
    ∑ i ∈ s, ∑ j ∈ s, rowLoss W i j =
      (rowProjection n s * W).trace.re^2 -
      (rowProjection n s * W * (rowProjection n s * W)).trace.re := by
  have h1 : ∀ i : Fin m, (blockAt W i i).trace =
      (embedBasis n i * (embedBasis n i)ᴴ * W).trace := by
    intro i
    exact Matrix.trace_mul_cycle _ _ _
  have h2 : ∀ i j, (blockAt W i j * blockAt W j i).trace =
      (embedBasis n i * (embedBasis n i)ᴴ * W *
        (embedBasis n j * (embedBasis n j)ᴴ * W)).trace := by
    intro i j
    unfold blockAt
    rw [← Matrix.mul_assoc _ _ (embedBasis n i), Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  simp only [rowLoss, h1, h2, Finset.sum_sub_distrib, rowProjection, sq,
    Matrix.trace_sum, Complex.re_sum,
    Finset.sum_mul, Finset.mul_sum]
  refine congrArg₂ (fun a b : ℝ => a-b) ?_ ?_ <;> exact Finset.sum_comm

theorem compression_deficit {W : Mat m n} (hw : BlockPositive W) (s : Finset (Fin m)) :
    (rowProjection n s * W).trace.re^2 -
      (rowProjection n s * W * (rowProjection n s * W)).trace.re ≤
    W.trace.re^2 - (W*W).trace.re := by
  have h : ∑ i ∈ s, ∑ j ∈ s, rowLoss W i j ≤ ∑ i, ∑ j, rowLoss W i j := by
    calc
      _ ≤ ∑ i ∈ s, ∑ j, rowLoss W i j := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ s) ?_
        exact fun j _ _ => rowLoss_nonneg hw i j
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        exact fun i _ _ => Finset.sum_nonneg fun j _ => rowLoss_nonneg hw i j
  have hu : rowProjection n (Finset.univ : Finset (Fin m)) = 1 := embed_resolution
  rw [sum_rowLoss, sum_rowLoss, hu, Matrix.one_mul] at h
  exact h

#print axioms compression_deficit
end Compression
end RankThreeEndpoint
