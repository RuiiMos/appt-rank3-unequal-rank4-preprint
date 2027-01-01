import RankThreeEndpoint.MainTheorem
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

noncomputable section
open scoped ComplexOrder
open Matrix
namespace RankThreeEndpoint
namespace Lift
variable {m n : ℕ}

theorem zero_of_re_trace {M : Local n} (h : M.PosSemidef) (hz : M.trace.re = 0) : M = 0 := by
  apply h.trace_eq_zero_iff.mp
  exact Complex.ext hz (Complex.nonneg_iff.mp h.trace_nonneg).2.symm

theorem psd_of_real {M : Local n} (h : M.IsHermitian)
    (hp : ∀ x, 0 ≤ (star x ⬝ᵥ M *ᵥ x).re) : M.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h
  intro x
  refine Complex.nonneg_iff.mpr ⟨hp x, ?_⟩
  have hi := congrArg Complex.im (h.star_dotProduct_mulVec_comm x x)
  rw [Complex.star_def, Complex.conj_im] at hi
  linarith

theorem marginal_herm {W : Mat m n} (hw : W.IsHermitian) : (marginalA W).IsHermitian := by
  change (marginalA W)ᴴ = marginalA W
  simp only [marginalA, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hw.eq, Matrix.mul_assoc]

theorem block_psd {W : Mat m n} (hw : BlockPositive W) (x : Fin m → ℂ) :
    (blockXY W x x).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_conjTranspose_mul_mul _ hw.1)
  intro y
  change 0 ≤ star y ⬝ᵥ blockXY W x x *ᵥ y
  rw [blockXY_eval]
  exact hw.2 x y

def quadLoss (W : Mat m n) (x : Fin m → ℂ) : Local m :=
  (blockXY W x x).trace • marginalA W -
  marginalA (W * (rowEmbed x n * (rowEmbed x n)ᴴ) * W)

theorem quadLoss_eval {W : Mat m n} (hw : BlockPositive W) (x y : Fin m → ℂ) :
    star y ⬝ᵥ quadLoss W x *ᵥ y = (blockXY W x x).trace * (blockXY W y y).trace -
      (blockXY W y x * (blockXY W y x)ᴴ).trace := by
  rw [quadLoss, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    marginalA_eval, marginalA_eval, smul_eq_mul]
  simp only [blockXY, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hw.1.eq, Matrix.mul_assoc]

theorem quadLoss_psd {W : Mat m n} (hw : BlockPositive W) (x : Fin m → ℂ) :
    (quadLoss W x).PosSemidef := by
  have hh : (W * (rowEmbed x n * (rowEmbed x n)ᴴ) * W).IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hw.1.eq,
      Matrix.mul_assoc]
  have ht := (block_psd hw x).trace_nonneg
  apply psd_of_real (((marginal_herm hw.1).smul (IsSelfAdjoint.of_nonneg ht)).sub
    (marginal_herm hh))
  intro y
  change 0 ≤ (star y ⬝ᵥ quadLoss W x *ᵥ y).re
  rw [quadLoss_eval hw, Complex.sub_re, Complex.mul_re, ← (Complex.nonneg_iff.mp ht).2,
    zero_mul, sub_zero, sub_nonneg, mul_comm]
  exact bp_block_frobenius hw y x

theorem quadLoss_trace {W : Mat m n} (hw : Witness W) (x : Fin m → ℂ) :
    (quadLoss W x).trace = star x ⬝ᵥ defectA W *ᵥ x := by
  rw [quadLoss, Matrix.trace_sub, Matrix.trace_smul, marginalA_trace, marginalA_trace,
    smul_eq_mul, hw.2, mul_one, defectA, marginalA_eval]
  simp only [blockXY, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  congr 1
  rw [Matrix.trace_mul_cycle W (rowEmbed x n * (rowEmbed x n)ᴴ) W,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]

theorem saturated_block {W : Mat m n} (hw : Witness W) (hd : deficit W = 0)
    (x y : Fin m → ℂ) : (blockXY W x y * (blockXY W x y)ᴴ).trace =
      (blockXY W y y).trace * (blockXY W x x).trace := by
  have ha := zero_of_re_trace (defectA_psd hw) ((defectA_trace hw).trans hd)
  have ht := quadLoss_trace hw y
  rw [ha, Matrix.zero_mulVec, dotProduct_zero] at ht
  have hq := (quadLoss_psd hw.1 y).trace_eq_zero_iff.mp ht
  have hh := quadLoss_eval hw.1 y x
  rw [hq, Matrix.zero_mulVec, dotProduct_zero] at hh
  exact (sub_eq_zero.mp hh.symm).symm

#print axioms saturated_block

def pair {r : ℕ} (M : Local r) (x y : Fin r → ℂ) := star x ⬝ᵥ M *ᵥ y

theorem pairing_star {M : Local n} (h : M.IsHermitian) (x y : Fin n → ℂ) :
    star (pair M x y) = pair M y x := h.star_dotProduct_mulVec_comm x y

theorem psd_loss {M : Local n} (hp : M.PosSemidef) :
    (M.trace • M - M*M).PosSemidef := by
  have hh : (M.trace • M - M*M).IsHermitian :=
    (hp.1.smul (IsSelfAdjoint.of_nonneg hp.trace_nonneg)).sub (by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, hp.1.eq])
  apply psd_of_real hh
  intro x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Complex.sub_re, sub_nonneg, Complex.mul_re,
    ← (Complex.nonneg_iff.mp hp.trace_nonneg).2, zero_mul, sub_zero]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => psd_dot_bound hp (Pi.single i 1) x
  have he : star x ⬝ᵥ (M*M) *ᵥ x = star (M *ᵥ x) ⬝ᵥ M *ᵥ x := by
    rw [star_mulVec, hp.1.eq, ← dotProduct_mulVec, mulVec_mulVec]
  rw [he]
  have hh' : (star (M *ᵥ x) ⬝ᵥ M *ᵥ x).re = ∑ i, ‖(M *ᵥ x) i‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hh']
  simpa [Matrix.trace, Complex.re_sum, Finset.sum_mul] using h

theorem sat_rank_one {M : Local n} (hp : M.PosSemidef) (ht : (M*M).trace = M.trace*M.trace)
    (x y : Fin n → ℂ) : pair M x y * pair M y x = pair M x x * pair M y y := by
  have h1 : M.trace • M - M*M = 0 := by
    apply (psd_loss hp).trace_eq_zero_iff.mp
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, ht, sub_self]
  let z := M *ᵥ x
  let B := pair M x x • M - vecMulVec z (star z)
  have hz : star z = star x ᵥ* M := by unfold z; rw [star_mulVec, hp.1.eq]
  have hq : ∀ w, pair B w w = pair M x x * pair M w w - pair M x w * pair M w x := by
    intro w
    unfold B pair
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, op_smul_eq_mul, hz, ← dotProduct_mulVec, mul_comm (star w ⬝ᵥ z)]
  have hB : B.PosSemidef := by
    have he : B.IsHermitian := by
      refine (hp.1.smul (IsSelfAdjoint.of_nonneg (hp.dotProduct_mulVec_nonneg x))).sub ?_
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_vecMulVec, star_star]
    apply psd_of_real he
    intro w
    change 0 ≤ (pair B w w).re
    rw [hq, ← pairing_star hp.1 x w, mul_comm (pair M x w), Complex.star_def,
      Complex.conj_mul', Complex.sub_re, sub_nonneg, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.mul_re, show (pair M x x).im = 0 from
        (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg x)).2.symm, zero_mul, sub_zero]
    exact psd_dot_bound hp x w
  have hb : B = 0 := by
    apply hB.trace_eq_zero_iff.mp
    unfold B
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_vecMulVec,
      dotProduct_comm, hz, ← dotProduct_mulVec]
    unfold z pair
    rw [mulVec_mulVec, ← sub_eq_zero.mp h1, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, mul_comm, sub_self]
  have hg := hq y
  rw [hb] at hg
  simp only [pair, Matrix.zero_mulVec, dotProduct_zero] at hg
  exact (sub_eq_zero.mp hg.symm).symm

theorem saturated_product {W : Mat m n} (hw : Witness W) (hd : deficit W = 0)
    (x : Fin m → ℂ) (y z : Fin n → ℂ) :
    pair (blockXY W x x) y z * pair (blockXY W x x) z y =
      pair (blockXY W x x) y y * pair (blockXY W x x) z z := by
  have h := block_psd hw.1 x
  have he := saturated_block hw hd x x
  rw [h.1.eq] at he
  exact sat_rank_one h he y z

#print axioms saturated_product

abbrev V (n : ℕ) := Fin n → ℂ

def kform (W : Mat m n) (p : V m) (q : V n) (x : V m) (y : V n) : ℂ :=
  star (prodVec p q) ⬝ᵥ W *ᵥ prodVec x y

theorem kform_diag (W : Mat m n) (p : V m) (q y : V n) :
    kform W p q p y = pair (blockXY W p p) q y := by
  unfold kform pair blockXY
  rw [← rowEmbed_mul p q, ← rowEmbed_mul p y, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, mulVec_mulVec]

theorem kform_trans (W : Mat m n) (p x : V m) (q y : V n) :
    kform (swapSides W) q p y x = kform W p q x y := by
  let e := Equiv.prodComm (Fin n) (Fin m)
  have he : ∀ a : V m, ∀ b : V n, prodVec b a = prodVec a b ∘ e := fun a b => by
    funext i; exact mul_comm _ _
  unfold kform
  change star (prodVec q p) ⬝ᵥ W.submatrix e e *ᵥ prodVec y x = _
  rw [he p q, he x y, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id]
  exact comp_equiv_dotProduct_comp_equiv (star (prodVec p q)) (W *ᵥ prodVec x y) e

theorem kform_diag_det {W : Mat m n} (hw : Witness W) (hd : deficit W = 0)
    (p : V m) (q y : V n) :
    kform W p q p q * kform W p y p y - kform W p q p y * kform W p y p q = 0 := by
  simp only [kform_diag]
  exact sub_eq_zero.mpr (saturated_product hw hd p q y).symm

theorem kform_sesq (W : Mat m n) (p x : V m) (q y : V n) (z : ℂ) :
    kform W (p+z • x) q (p+z • x) y = kform W p q p y + z * kform W p q x y +
      star z * kform W x q p y + (star z*z) * kform W x q x y := by
  have he : ∀ u : V n, prodVec (p+z • x) u = prodVec p u + z • prodVec x u := by
    intro u
    funext i
    simp [prodVec, add_mul, mul_assoc]
  simp only [kform, he, star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem phase_extract (a b c d e f g : ℂ)
    (h : ∀ z : ℂ, z^2*a + z*star z*b + star z ^2*c + z*d + star z*e +
      z^2*star z*f + z*star z^2*g = 0) : a = 0 := by
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h Complex.I
  have h4 := h (-Complex.I)
  have h5 := h (1+Complex.I)
  have h6 := h (-(1+Complex.I))
  simp only [star_add, star_one, star_neg, Complex.star_def, Complex.conj_I] at h1 h2 h3 h4 h5 h6
  have ha : a+b+c = 0 := by linear_combination (h1 + h2)/2
  have hb : -a+b-c = 0 := by
    linear_combination (h3 + h4)/2 - (a-b+c) * Complex.I_sq
  have hc : Complex.I*a+b-Complex.I*c = 0 := by
    linear_combination (h5+h6)/4 - (a-b+c)/2 * Complex.I_sq
  have hd : a-c = 0 := by
    have he : Complex.I*(a-c) = 0 := by linear_combination hc - (ha+hb)/2
    exact (mul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  linear_combination (ha-hb)/4 + hd/2

set_option maxHeartbeats 1000000 in
theorem independent_det {W : Mat m n} (hw : Witness W) (hd : deficit W = 0)
    (p x : V m) (q y : V n) :
    kform W p q x q * kform W p y x y = kform W p q x y * kform W p y x q := by
  let A := kform W p q p q
  let B := kform W p y p y
  let C := kform W p q p y
  let D := kform W p y p q
  let a := kform W p q x q
  let b := kform W p y x y
  let c := kform W p q x y
  let d := kform W p y x q
  let j := kform W x q p q
  let k := kform W x y p y
  let l := kform W x q p y
  let o := kform W x y p q
  let J := kform W x q x q
  let K := kform W x y x y
  let L := kform W x q x y
  let O := kform W x y x q
  apply sub_eq_zero.mp
  apply phase_extract (a*b-c*d) (A*K+B*J-C*O-D*L+a*k+b*j-c*o-d*l) (j*k-l*o)
    (A*b+B*a-C*d-D*c) (A*k+B*j-C*o-D*l) (a*K+b*J-c*O-d*L) (j*K+k*J-l*O-o*L)
  intro z
  have he := kform_diag_det hw hd (p+z • x) q y
  simp only [kform_sesq] at he
  unfold A B C D a b c d j k l o J K L O
  linear_combination he - kform_diag_det hw hd p q y -
    (z^2 * star z^2) * kform_diag_det hw hd x q y

#print axioms independent_det

theorem kform_herm {W : Mat m n} (hw : W.IsHermitian) (p x : V m) (q y : V n) :
    star (kform W p q x y) = kform W x y p q := hw.star_dotProduct_mulVec_comm _ _

theorem kform_add₁ (W : Mat m n) (p r x : V m) (q y : V n) :
    kform W (p+r) q x y = kform W p q x y + kform W r q x y := by
  have he : prodVec (p+r) q = prodVec p q + prodVec r q := by
    funext i; simp [prodVec, add_mul]
  rw [kform, he, star_add, add_dotProduct]; rfl

theorem kform_add₂ (W : Mat m n) (p x : V m) (q r y : V n) :
    kform W p (q+r) x y = kform W p q x y + kform W p r x y := by
  have he : prodVec p (q+r) = prodVec p q + prodVec p r := by
    funext i; simp [prodVec, mul_add]
  rw [kform, he, star_add, add_dotProduct]; rfl

theorem kform_add₃ (W : Mat m n) (p x r : V m) (q y : V n) :
    kform W p q (x+r) y = kform W p q x y + kform W p q r y := by
  have he : prodVec (x+r) y = prodVec x y + prodVec r y := by
    funext i; simp [prodVec, add_mul]
  rw [kform, he, Matrix.mulVec_add, dotProduct_add]; rfl

theorem kform_add₄ (W : Mat m n) (p x : V m) (q y r : V n) :
    kform W p q x (y+r) = kform W p q x y + kform W p q x r := by
  have he : prodVec x (y+r) = prodVec x y + prodVec x r := by
    funext i; simp [prodVec, mul_add]
  rw [kform, he, Matrix.mulVec_add, dotProduct_add]; rfl

theorem scalar_split {A B b b' c d e f : ℂ}
    (hs : (A+c)*(B+f) = (b+d)*(b'+e)) (ht : A*B = b*b') (hu : c*f = d*e) :
    (A*d-b*c)*(A*e-b'*c) = 0 ∧ A*f+c*B = b*e+b'*d := by
  have he : A*f+c*B = b*e+b'*d := by linear_combination hs-ht-hu
  refine ⟨?_,he⟩
  linear_combination A*c*he - A^2*hu - c^2*ht

theorem branch_eq {A B b c d e f : ℂ} (hA : A ≠ 0)
    (h1 : A*B = b*star b) (h2 : A*f+c*B = b*e+star b*d) (he : A*e-star b*c = 0) :
    A*f = star b*d := by
  apply mul_left_cancel₀ hA
  linear_combination A*h2-c*h1+b*he

theorem additive_factor {α : Type} [Add α] (f g : α → ℂ)
    (hf : ∀ x y, f (x+y) = f x + f y) (hg : ∀ x y, g (x+y) = g x + g y)
    (h : ∀ x, f x * g x = 0) : (∀ x, f x = 0) ∨ (∀ x, g x = 0) := by
  by_cases h0 : ∀ x, f x = 0
  · exact Or.inl h0
  push Not at h0
  obtain ⟨x,hx⟩ := h0
  right
  intro y
  have hy := h (x+y)
  rw [hf, hg, (mul_eq_zero.mp (h x)).resolve_left hx, zero_add, add_mul, h, add_zero] at hy
  exact (mul_eq_zero.mp hy).resolve_left hx

theorem additive_factor_two {α β : Type} [Add α] [Add β] (f g : α → β → ℂ)
    (hf : ∀ x y z, f (x+y) z = f x z + f y z) (hg : ∀ x y z, g (x+y) z = g x z + g y z)
    (hf' : ∀ x y z, f x (y+z) = f x y + f x z) (hg' : ∀ x y z, g x (y+z) = g x y + g x z)
    (h : ∀ x y, f x y * g x y = 0) : (∀ x y, f x y = 0) ∨ (∀ x y, g x y = 0) := by
  by_cases h0 : ∀ x y, f x y = 0
  · exact Or.inl h0
  push Not at h0
  obtain ⟨x,y,hxy⟩ := h0
  right
  intro u v
  have hh : ∀ t, f t y * g t v = 0 := by
    intro t
    rcases additive_factor (f t) (g t) (hf' t) (hg' t) (h t) with ht|ht
    · rw [ht y, zero_mul]
    · rw [ht v, mul_zero]
  exact (additive_factor (fun t => f t y) (fun t => g t v) (fun i j => hf i j y)
    (fun i j => hg i j v) hh).resolve_left (fun ha => hxy (ha x)) u

theorem kform_split {W : Mat m n} (hw : Witness W) (hd : deficit W = 0)
    (p x : V m) (q y : V n) :
    let A := kform W p q p q
    let b := kform W p q p y
    let c := kform W p q x q
    let d := kform W p q x y
    let e := kform W p y x q
    (A*d-b*c)*(A*e-star b*c) = 0 ∧
      A*kform W p y x y + c*kform W p y p y = b*e+star b*d := by
  have hs := independent_det hw hd p (p+x) q y
  simp only [kform_add₃] at hs
  simp only [kform_herm hw.1.1]
  exact scalar_split hs (independent_det hw hd p p q y) (independent_det hw hd p x q y)

theorem global_split {W : Mat m n} (hw : Witness W) (hd : deficit W = 0)
    (p : V m) (q : V n) :
    (∀ x y, kform W p q p q * kform W p q x y - kform W p q p y * kform W p q x q = 0) ∨
    (∀ x y, kform W p q p q * kform W p y x q - star (kform W p q p y) * kform W p q x q = 0) := by
  refine additive_factor_two (fun x y => kform W p q p q * kform W p q x y -
    kform W p q p y * kform W p q x q) (fun x y => kform W p q p q * kform W p y x q -
    star (kform W p q p y) * kform W p q x q) ?_ ?_ ?_ ?_ (fun x y => (kform_split hw hd p x q y).1)
  all_goals
    intro x y z
    simp only [kform_add₂, kform_add₃, kform_add₄, star_add]
    ring

#print axioms global_split

variable {m n : ℕ}

theorem kform_scale₁ (W : Mat m n) (p x : V m) (q y : V n) (z : ℂ) :
    kform W (z • p) q x y = star z * kform W p q x y := by
  have he : prodVec (z • p) q = z • prodVec p q := by funext i; simp [prodVec, mul_assoc]
  rw [kform, he, star_smul, smul_dotProduct, smul_eq_mul]; rfl

theorem kform_scale₂ (W : Mat m n) (p x : V m) (q y : V n) (z : ℂ) :
    kform W p (z • q) x y = star z * kform W p q x y := by
  have he : prodVec p (z • q) = z • prodVec p q := by funext i; simp [prodVec]; ring
  rw [kform, he, star_smul, smul_dotProduct, smul_eq_mul]; rfl

theorem kform_scale₃ (W : Mat m n) (p x : V m) (q y : V n) (z : ℂ) :
    kform W p q (z • x) y = z * kform W p q x y := by
  have he : prodVec (z • x) y = z • prodVec x y := by funext i; simp [prodVec, mul_assoc]
  rw [kform, he, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl

theorem kform_scale₄ (W : Mat m n) (p x : V m) (q y : V n) (z : ℂ) :
    kform W p q x (z • y) = z * kform W p q x y := by
  have he : prodVec x (z • y) = z • prodVec x y := by funext i; simp [prodVec]; ring
  rw [kform, he, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl

theorem polar_zero {α : Type} [Add α] [SMul ℂ α] (f : α → α → ℂ)
    (hdiag : ∀ x, f x x = 0)
    (hplus : ∀ x y (z : ℂ), f (x + z • y) (x + z • y) =
      f x x + z * f x y + star z * f y x + (star z * z) * f y y) :
    ∀ x y, f x y = 0 := by
  intro x y
  have h1 := hplus x y 1
  have h2 := hplus x y Complex.I
  simp only [hdiag, star_one, Complex.star_def, Complex.conj_I, one_mul, mul_zero,
    add_zero, zero_add] at h1 h2
  have h3 : Complex.I * (f x y - f y x) = 0 := by linear_combination -h2
  have h4 := (mul_eq_zero.mp h3).resolve_left Complex.I_ne_zero
  linear_combination (h4 - h1)/2

theorem independent_det_swap {W : Mat m n} (hw : Witness W) (hd : deficit W = 0)
    (p x : V m) (q y : V n) :
    kform W p q p y * kform W x q x y = kform W p q x y * kform W x q p y := by
  have hd' : deficit (swapSides W) = 0 := by
    rw [← defectA_trace (swapSides_witness hw)]
    exact (defectB_trace hw).trans hd
  simpa only [kform_trans] using independent_det (swapSides_witness hw) hd' q y p x

theorem pure_column {W : Mat m n} (hw : Witness W) (hd : deficit W = 0)
    {p : V m} {q : V n} (ha : kform W p q p q ≠ 0)
    (he : ∀ x y, kform W p q p q * kform W p y x q -
      star (kform W p q p y) * kform W p q x q = 0) (x : V m) (v y : V n) :
    kform W p q p q * kform W p v x y = kform W p v p q * kform W p q x y := by
  let f := fun v y => kform W p q p q * kform W p v x y - kform W p v p q * kform W p q x y
  apply sub_eq_zero.mp
  refine polar_zero f ?_ ?_ v y
  · intro z
    have hh := independent_det hw hd p p q z
    rw [← kform_herm hw.1.1 p p q z] at hh
    unfold f
    rw [← kform_herm hw.1.1 p p q z]
    exact sub_eq_zero.mpr (branch_eq ha hh (kform_split hw hd p x q z).2 (he x z))
  · intro i j z
    simp only [f, kform_add₂, kform_add₄, kform_scale₂, kform_scale₄]
    ring

theorem pure_form {W : Mat m n} (hw : Witness W) (hd : deficit W = 0)
    {p : V m} {q : V n} (ha : kform W p q p q ≠ 0)
    (he : ∀ x y, kform W p q p q * kform W p y x q -
      star (kform W p q p y) * kform W p q x q = 0) (r x : V m) (v y : V n) :
    kform W p q p q * kform W r v x y = kform W r v p q * kform W p q x y := by
  have hdiag : ∀ w : V n,
      kform W p q p q * kform W r w x w = kform W r w p q * kform W p q x w := by
    let F := fun w : V n => kform W p q p q * kform W r w x w - kform W r w p q * kform W p q x w
    have hf : ∀ w, kform W p q p w ≠ 0 → F w = 0 := by
      intro w hb
      have h1 := pure_column hw hd ha he x w w
      have h2 := congrArg star (pure_column hw hd ha he r w w)
      simp only [star_mul, kform_herm hw.1.1] at h2
      have h3 := pure_column hw hd ha he p w w
      have h4 := independent_det_swap hw hd p r w w
      have h5 := independent_det_swap hw hd p x w w
      have h6 := independent_det_swap hw hd p (r+x) w w
      have hpolar : kform W p w p w * kform W r w x w = kform W p w x w * kform W r w p w := by
        let f := fun u t => kform W p w p w * kform W u w t w - kform W p w t w * kform W u w p w
        apply sub_eq_zero.mp
        refine polar_zero f (fun u => sub_eq_zero.mpr (independent_det_swap hw hd p u w w)) ?_ r x
        intro i j z
        simp only [f, kform_add₁, kform_add₃, kform_scale₁, kform_scale₃]
        ring
      have hb' : kform W p w p q ≠ 0 := by
        rw [← kform_herm hw.1.1 p p q w]
        exact star_ne_zero.mpr hb
      apply mul_left_cancel₀ (mul_ne_zero hb hb')
      unfold F
      rw [mul_zero]
      linear_combination (kform W p q p q)^2*hpolar -
        (kform W p q p q)*(kform W r w x w)*h3 +
        (kform W r w p w)*(kform W p q p q)*h1 +
        (kform W p w p q)*(kform W p q x w)*h2
    intro w
    apply sub_eq_zero.mp
    by_cases hb : kform W p q p w = 0
    · have h1 := hf (w+q) (by rw [kform_add₄, hb, zero_add]; exact ha)
      have h2 := hf (w+(-1 : ℂ) • q) (by
        rw [kform_add₄, kform_scale₄, hb, zero_add, neg_one_mul]; exact neg_ne_zero.mpr ha)
      have h3 := hf q ha
      simp only [F, kform_add₂, kform_add₄, kform_scale₂, kform_scale₄, star_neg, star_one] at h1 h2 h3
      linear_combination (h1+h2)/2-h3
    · exact hf w hb
  let f := fun v y => kform W p q p q * kform W r v x y - kform W r v p q * kform W p q x y
  apply sub_eq_zero.mp
  refine polar_zero f (fun w => sub_eq_zero.mpr (hdiag w)) ?_ v y
  intro i j z
  simp only [f, kform_add₂, kform_add₄, kform_scale₂, kform_scale₄]
  ring

#print axioms pure_form

theorem pt_product (W : Mat m n) (p x : V m) (q y : V n) :
    kform (pt W) p q x y = kform W p (star y) x (star q) := by
  simp only [kform, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, prodVec, pt, Pi.star_apply,
    star_mul, star_star, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem pt_witness {W : Mat m n} (h : Witness W) : Witness (pt W) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply Matrix.ext
    intro i j
    exact h.1.1.apply (i.1,j.2) (j.1,i.2)
  · intro x y
    change 0 ≤ kform (pt W) x y x y
    rw [pt_product]
    exact h.1.2 _ _
  · exact h.2

theorem pt_deficit (W : Mat m n) : deficit (pt W) = deficit W := by
  unfold deficit
  rw [pt_trace]

theorem basis_kform (W : Mat m n) (i j : Idx m n) :
    kform W (Pi.single i.1 1) (Pi.single i.2 1) (Pi.single j.1 1) (Pi.single j.2 1) = W i j := by
  have h : ∀ k : Idx m n, prodVec (Pi.single k.1 1) (Pi.single k.2 1) = Pi.single k 1 := by
    rintro ⟨k,l⟩
    funext p
    by_cases h : p.1 = k <;> simp [prodVec, Pi.single_apply, Prod.ext_iff, h]
  rw [kform, h i, h j, Matrix.mulVec_single_one]
  simp

theorem pure_of_second {W : Mat m n} (hw : Witness W) (hd : deficit W = 0)
    {p : V m} {q : V n} (ha : kform W p q p q ≠ 0)
    (he : ∀ x y, kform W p q p q * kform W p y x q -
      star (kform W p q p y) * kform W p q x q = 0) :
    ∃ z : Idx m n → ℂ, W = vecMulVec z (star z) := by
  let A := kform W p q p q
  have h0 : 0 ≤ A := hw.1.2 p q
  have ha' : A ≠ 0 := ha
  have hr : ((A.re : ℝ) : ℂ) = A := Complex.ext rfl (Complex.nonneg_iff.mp h0).2
  let s : ℂ := (Real.sqrt A.re : ℂ)
  have hs : s * star s = A := by
    unfold s
    rw [Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (Complex.nonneg_iff.mp h0).1, hr]
  let z := fun i : Idx m n => kform W (Pi.single i.1 1) (Pi.single i.2 1) p q
  refine ⟨fun i => z i / s, ?_⟩
  apply Matrix.ext
  intro i j
  change W i j = z i / s * star (z j / s)
  rw [star_div₀, div_mul_div_comm, hs, eq_div_iff ha', mul_comm (W i j)]
  unfold z A
  rw [kform_herm hw.1.1, ← basis_kform W i j]
  exact pure_form hw hd ha he _ _ _ _

theorem zero_deficit_classification {W : Mat m n} (hw : Witness W) (hd : deficit W = 0) :
    (∃ z : Idx m n → ℂ, W = vecMulVec z (star z)) ∨
      (∃ z : Idx m n → ℂ, pt W = vecMulVec z (star z)) := by
  obtain ⟨i,hi⟩ : ∃ i, W i i ≠ 0 := by
    by_contra! ht
    have hz : W.trace = 0 := by simp [Matrix.trace, ht]
    exact zero_ne_one (hz.symm.trans hw.2)
  let p : V m := Pi.single i.1 1
  let q : V n := Pi.single i.2 1
  have ha : kform W p q p q ≠ 0 := (basis_kform W i i).trans_ne hi
  rcases global_split hw hd p q with h|h
  · right
    apply pure_of_second (pt_witness hw) ((pt_deficit W).trans hd) (p := p) (q := star q)
    · rw [pt_product, star_star]
      exact ha
    · intro x y
      simp only [pt_product, star_star, kform_herm hw.1.1]
      exact h x (star y)
  · left
    exact pure_of_second hw hd ha h

#print axioms zero_deficit_classification

def cayleyPhase (r : ℝ) := (1+(r:ℂ)*Complex.I)/(1-(r:ℂ)*Complex.I)

theorem phase_nonzero (r : ℝ) : 1-(r:ℂ)*Complex.I ≠ 0 ∧ 1+(r:ℂ)*Complex.I ≠ 0 := by
  constructor <;> intro h <;> have hh := congrArg Complex.re h <;> simp at hh

theorem phase_norm (r : ℝ) : star (cayleyPhase r) * cayleyPhase r = 1 := by
  unfold cayleyPhase
  rw [star_div₀,star_add,star_sub,star_one,star_mul,Complex.star_def,Complex.conj_I,
    Complex.conj_ofReal,neg_mul,mul_comm Complex.I,sub_neg_eq_add,← sub_eq_add_neg,
    div_mul_div_comm,mul_comm (1-(r:ℂ)*Complex.I),div_self]
  exact mul_ne_zero (phase_nonzero r).2 (phase_nonzero r).1

theorem phase_inj : Function.Injective cayleyPhase := by
  intro x y h
  have he := (div_eq_div_iff (phase_nonzero x).1 (phase_nonzero y).1).mp h
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ Complex.I_ne_zero
  linear_combination he/2

theorem unit_shift (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ z : ℂ, star z * z = 1 ∧ IsUnit (z • (1 : Local n) - U.val) := by
  have h := (Matrix.finite_spectrum U.val).preimage (f := cayleyPhase) phase_inj.injOn
  obtain ⟨r,hr⟩ := h.exists_notMem
  refine ⟨cayleyPhase r, phase_norm r, ?_⟩
  have hm : cayleyPhase r ∉ spectrum ℂ U.val := hr
  rw [spectrum.notMem_iff,Algebra.algebraMap_eq_smul_one] at hm
  exact hm

theorem herm_cayley (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ (H : Local n) (z : ℂ), H.IsHermitian ∧
      H * (z • (1 : Local n) - U.val) = Complex.I • (z • (1 : Local n) + U.val) := by
  obtain ⟨z,hz,hu⟩ := unit_shift U
  let C := z • (1 : Local n) - U.val
  let N := Complex.I • (z • (1 : Local n) + U.val)
  have hU : U.valᴴ*U.val = 1 := U.property.1
  have he : Nᴴ*C = Cᴴ*N := by
    unfold N C
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul]
    have hi : star Complex.I = -Complex.I := Complex.conj_I
    rw [hi,neg_smul,add_mul,sub_mul,mul_sub,mul_sub,mul_add,mul_add]
    simp only [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul,mul_comm z (star z),hz,one_smul,hU]
    rw [← smul_neg]
    congr 1
    abel
  let H := N*C⁻¹
  have hHC : H*C=N := by
    unfold H
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),mul_one]
  refine ⟨H,z,?_,hHC⟩
  change Hᴴ = H
  have hC : IsUnit Cᴴ := isUnit_star.mpr hu
  apply hC.mul_left_cancel
  apply hu.mul_right_cancel
  change Cᴴ*Hᴴ*C = Cᴴ*H*C
  rw [← Matrix.conjTranspose_mul,hHC,he,Matrix.mul_assoc Cᴴ H,hHC]

theorem unitary_diagonalize (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ (V : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ),
      V.valᴴ * U.val * V.val = diagonal d ∧ ∀ i, ‖d i‖ = 1 := by
  obtain ⟨H,z,hh,he⟩ := herm_cayley U
  let V := hh.eigenvectorUnitary
  let D := diagonal (RCLike.ofReal ∘ hh.eigenvalues : Fin n → ℂ)
  let X := V.valᴴ * U.val * V.val
  have hv : V.valᴴ * V.val = 1 := V.property.1
  have hv' : V.val * V.valᴴ = 1 := V.property.2
  have hd : V.valᴴ * H * V.val = D := by
    simpa only [V,D,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose]
      using hh.conjStarAlgAut_star_eigenvectorUnitary
  have he' : z • D - D*X = Complex.I • (z • (1 : Local n) + X) := by
    rw [mul_sub, Matrix.mul_smul, Matrix.mul_one] at he
    have ho := congrArg (fun M => V.valᴴ * M * V.val) he
    have hX : V.valᴴ * (H * U.val) * V.val = D * X := by
      unfold X
      rw [← hd]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V.val V.valᴴ,hv',one_mul]
    simp only [Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul,mul_add,add_mul,
      Matrix.mul_one,hX,hd,hv] at ho
    exact ho
  let d := fun i => X i i
  have hx : X = diagonal d := by
    apply Matrix.ext
    intro i j
    by_cases h : i=j
    · subst j; simp [d]
    rw [Matrix.diagonal_apply_ne _ h]
    have hz := congrArg (fun M => M i j) he'
    simp only [D, Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h,Matrix.diagonal_mul,
      Function.comp_apply,mul_zero,zero_add,zero_sub] at hz
    have hne : (hh.eigenvalues i : ℂ)+Complex.I ≠ 0 := by
      intro heq
      have h := congrArg Complex.im heq
      simp at h
    apply mul_left_cancel₀ hne
    rw [mul_zero]
    change -((hh.eigenvalues i : ℂ)*X i j) = Complex.I * X i j at hz
    linear_combination -hz
  refine ⟨V,d,hx,?_⟩
  have hu : U.valᴴ*U.val = 1 := U.property.1
  have hxx : Xᴴ*X=1 := by
    unfold X
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.val V.valᴴ,hv',one_mul, ← Matrix.mul_assoc U.valᴴ U.val,hu,one_mul,hv]
  rw [hx,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal] at hxx
  intro i
  have hi := congrArg (fun M => M i i) hxx
  simp only [Matrix.diagonal_apply_eq, Pi.star_apply,Matrix.one_apply_eq] at hi
  have h := congrArg norm hi
  simp only [norm_mul,norm_star,norm_one] at h
  nlinarith [norm_nonneg (d i)]

#print axioms unitary_diagonalize

theorem trace_unitary_bound {W : Mat m n} (hw : BlockPositive W) (x y : V m)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ‖(U.val * blockXY W x y).trace‖^2 ≤ (blockXY W x x).trace.re * (blockXY W y y).trace.re := by
  obtain ⟨Q,d,hq,hd⟩ := unitary_diagonalize U
  let A := blockXY W x y
  have hu : Q.val*Q.valᴴ=1 := Q.property.2
  have he : (U.val*A).trace = (diagonal d * (Q.valᴴ*A*Q.val)).trace := by
    rw [← hq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q.val Q.valᴴ,hu,one_mul,Matrix.trace_mul_comm Q.valᴴ]
    simp only [Matrix.mul_assoc,hu,Matrix.mul_one]
  apply le_trans _ (bp_trace_norm_diagonal hw x y Q)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [he]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,unitary_column_eval]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul,hd,one_mul])

theorem complete_columns (A : Local n) (s : Fin n → ℝ)
    (ha : Aᴴ*A = diagonal (fun i => if s i = 0 then (0 : ℂ) else 1)) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, U.val * diagonal (fun i => (s i : ℂ)) =
      A * diagonal (fun i => (s i : ℂ)) := by
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun i => WithLp.toLp 2 (A.col i)
  let S : Set (Fin n) := {i | s i ≠ 0}
  have ho : Orthonormal ℂ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change (Aᴴ*A) i.val j.val = _
    rw [ha,Matrix.diagonal_apply]
    have h : s i.val ≠ 0 := i.property
    simp [h, Subtype.ext_iff]
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨U,?_⟩
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal,Matrix.mul_diagonal]
  by_cases h : s j = 0
  · simp [h]
  · have he : U.val i j = A i j := congrArg (fun x : EuclideanSpace ℂ (Fin n) => x i) (hb j h)
    rw [he]

#print axioms complete_columns
#print axioms trace_unitary_bound
theorem svd_col_zero {X : Matrix (Fin m) (Fin n) ℂ} (i : Fin n) (h : (Xᴴ * X) i i = 0) :
    ∀ k, X k i = 0 := by
  have he := congrArg Complex.re h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] at he
  intro k
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖X i _‖)).mp he k
    (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)

theorem column_svd (Z : Local n) :
    ∃ (A : Local n) (B : Matrix.unitaryGroup (Fin n) ℂ) (s : Fin n → ℝ),
      (∀ i, 0 ≤ s i) ∧ Aᴴ*A = diagonal (fun i => if s i = 0 then (0 : ℂ) else 1) ∧
      Z = A * diagonal (fun i => (s i : ℂ)) * B.valᴴ := by
  let G := Zᴴ * Z
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  let U := hG.1.eigenvectorUnitary
  let B := U.val
  let X := Z * B
  let s := fun i => Real.sqrt (hG.1.eigenvalues i)
  let D := diagonal (fun i => (s i : ℂ)⁻¹)
  let A := X * D
  have hB : Bᴴ * B = 1 := U.property.1
  have hB' : B * Bᴴ = 1 := U.property.2
  have hs : ∀ i, s i ^ 2 = hG.1.eigenvalues i := fun i => Real.sq_sqrt (hG.eigenvalues_nonneg i)
  have hx : Xᴴ * X = diagonal (fun i => (s i : ℂ)^2) := by
    have he := hG.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at he
    have he' : Bᴴ * G * B = diagonal (RCLike.ofReal ∘ hG.1.eigenvalues) := he
    have hi : Xᴴ * X = Bᴴ * G * B := by
      unfold X G
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hi, he']
    apply congrArg diagonal
    funext i
    rw [← Complex.ofReal_pow, hs]; rfl
  refine ⟨A, U, s,fun i => Real.sqrt_nonneg _,?_,?_⟩
  · have hD : Dᴴ = D := by
      simp [D, Matrix.diagonal_conjTranspose]
    unfold A
    rw [Matrix.conjTranspose_mul, hD, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hx]
    unfold D
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    by_cases h : s i = 0
    · simp [h]
    · have hi : (s i : ℂ) ≠ 0 := by exact_mod_cast h
      simp [sq, h, hi]
  · have he : A * diagonal (fun i => (s i : ℂ)) = X := by
      apply Matrix.ext
      intro k i
      unfold A D
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
      by_cases h : s i = 0
      · have h0 : (Xᴴ * X) i i = 0 := by rw [hx, Matrix.diagonal_apply_eq, h]; simp
        simp [svd_col_zero i h0 k]
      · have hi : (s i : ℂ) ≠ 0 := by exact_mod_cast h
        rw [mul_assoc, inv_mul_cancel₀ hi, mul_one]
    change Z = A * diagonal (fun i => (s i : ℂ)) * Bᴴ
    rw [he]
    unfold X
    rw [Matrix.mul_assoc, hB', Matrix.mul_one]


theorem full_svd (Z : Local n) :
    ∃ (A B : Matrix.unitaryGroup (Fin n) ℂ) (s : Fin n → ℝ),
      (∀ i, 0 ≤ s i) ∧ Z = A.val * diagonal (fun i => (s i : ℂ)) * B.valᴴ := by
  obtain ⟨A,B,s,hs,ha,h⟩ := column_svd Z
  obtain ⟨U,hU⟩ := complete_columns A s ha
  exact ⟨U,B,s,hs,by rw [hU];exact h⟩

theorem scalar_wedge (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (a : Finset (Fin n)) :
    (∑ i ∈ a, s i^2) ≤ (∑ i ∈ a, s i)^2 ∧
      2*((∑ i ∈ a, s i^2)^2-∑ i ∈ a, s i^4) ≤ ((∑ i ∈ a, s i)^2-∑ i ∈ a, s i^2)^2 := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a h ih =>
    simp only [Finset.sum_insert h]
    have h0 := sub_nonneg.mpr ih.1
    have h1 := mul_nonneg (hs i) (Finset.sum_nonneg (s := a) (fun j _ => hs j))
    exact ⟨by linarith [ih.1],by linarith [ih.2,mul_nonneg h1 h0,mul_nonneg (sq_nonneg (s i)) h0]⟩

theorem wedge_svd_identity (Z : Local n) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, (Z*Zᴴ).trace.re ≤ ‖(U.val*Z).trace‖^2 ∧
      2*((Z*Zᴴ).trace.re^2-((Z*Zᴴ)*(Z*Zᴴ)).trace.re) ≤
        (‖(U.val*Z).trace‖^2-(Z*Zᴴ).trace.re)^2 := by
  obtain ⟨A,B,s,hs,hz⟩ := full_svd Z
  let D := diagonal (fun i => (s i : ℂ))
  let U := B * star A
  have h1 : A.valᴴ*A.val=1 := A.property.1
  have h2 : B.valᴴ*B.val=1 := B.property.1
  have hD : Dᴴ = D := by simp [D]
  have hU : (U.val * Z).trace = D.trace := by
    change (B.val*A.valᴴ * Z).trace = D.trace
    change Z = A.val * D * B.valᴴ at hz
    rw [hz]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A.valᴴ A.val,h1,one_mul,Matrix.trace_mul_comm B.val,
      Matrix.mul_assoc,h2,mul_one]
  have hZ : Z*Zᴴ = A.val*(D*D)*A.valᴴ := by
    change Z = A.val * D * B.valᴴ at hz
    rw [hz, Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hD]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B.valᴴ B.val,h2,one_mul]
  have ht : (Z*Zᴴ).trace.re = ∑ i, s i^2 := by
    rw [hZ,Matrix.trace_mul_cycle,h1,one_mul]
    unfold D
    simp [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum,Complex.mul_re,sq]
  have h4 : ((Z*Zᴴ)*(Z*Zᴴ)).trace.re = ∑ i, s i^4 := by
    have he : Z*Zᴴ*(Z*Zᴴ) = A.val*((D*D)*(D*D))*A.valᴴ := by
      rw [hZ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A.valᴴ A.val,h1,one_mul]
    rw [he,Matrix.trace_mul_cycle,h1,one_mul]
    unfold D
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.mul_re,Complex.mul_im];ring
  refine ⟨U,?_⟩
  rw [hU,ht,h4]
  unfold D
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum,Complex.norm_real, Real.norm_eq_abs,sq_abs]
  exact scalar_wedge s hs _

theorem block_wedge_bound {W : Mat m n} (hw : BlockPositive W) (x y : V m) :
    let Z := blockXY W x y
    2*((Z*Zᴴ).trace.re^2-((Z*Zᴴ)*(Z*Zᴴ)).trace.re) ≤
      (star x ⬝ᵥ (quadLoss W y) *ᵥ x).re^2 := by
  obtain ⟨U,h1,h2⟩ := wedge_svd_identity (blockXY W x y)
  have hu := trace_unitary_bound hw x y U
  apply h2.trans
  apply pow_le_pow_left₀ (sub_nonneg.mpr h1)
  rw [quadLoss_eval hw,Complex.sub_re,Complex.mul_re,
    ← (Complex.nonneg_iff.mp (block_psd hw y).trace_nonneg).2,zero_mul,sub_zero]
  linarith

#print axioms block_wedge_bound

namespace Fourth
abbrev Phase (m : ℕ) := Fin m → Fin 4

def root (i : Fin 4) : ℂ := Complex.I ^ i.val

theorem root_next (i : Fin 4) : root (i+1) = Complex.I * root i := by
  have h : Complex.I^4 = 1 := by rw [show (4 : ℕ) = 2*2 from rfl,pow_mul,Complex.I_sq];norm_num
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl <;> norm_num [root, Fin.val_add, pow_succ, Complex.I_mul_I, mul_assoc]

theorem root_norm (i : Fin 4) : star (root i) * root i = 1 := by
  rw [root,star_pow, ← mul_pow,Complex.star_def,Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg,one_pow]

def flat (s : Phase m) : V m := fun i => root (s i)
def rotate (i : Fin m) : Phase m ≃ Phase m := Equiv.addRight (Pi.single i 1)

theorem flat_rotate (s : Phase m) (i j : Fin m) :
    flat (rotate i s) j = if j=i then Complex.I*flat s j else flat s j := by
  by_cases h : j=i <;> simp [rotate,flat,h,root_next]

def mono4 (i j k l : Fin m) (x : V m) : ℂ := x i*x j * star (x k*x l)

def total (i j k l : Fin m) := ∑ s : Phase m, mono4 i j k l (flat s)

theorem vanish (i j k l : Fin m) (hk : i ≠ k) (hl : i ≠ l) : total i j k l = 0 := by
  have ht := Equiv.sum_comp (rotate i) (fun s => mono4 i j k l (flat s))
  by_cases h : j = i
  · have he : ∀ s, mono4 i j k l (flat (rotate i s)) = -mono4 i j k l (flat s) := by
      intro s
      simp only [mono4,flat_rotate,h,Ne.symm hk,Ne.symm hl,↓reduceIte]
      linear_combination (flat s i * flat s i * star (flat s k*flat s l))*Complex.I_sq
    simp only [he,Finset.sum_neg_distrib] at ht
    unfold total
    linear_combination -ht/2
  · have he : ∀ s, mono4 i j k l (flat (rotate i s)) = Complex.I*mono4 i j k l (flat s) := by
      intro s
      simp only [mono4,flat_rotate,h,Ne.symm hk,Ne.symm hl,↓reduceIte]
      ring
    simp only [he,← Finset.mul_sum] at ht
    have hne : Complex.I - 1 ≠ 0 := by intro hx; have := congrArg Complex.im hx; simp at this
    apply mul_left_cancel₀ hne
    unfold total
    rw [mul_zero,sub_mul,one_mul,sub_eq_zero]
    exact ht

theorem total_star (i j k l : Fin m) : total i j k l = star (total k l i j) := by
  simp only [total,star_sum,mono4]
  apply Finset.sum_congr rfl
  intro s _
  rw [star_mul (flat s k * flat s l),star_star]

theorem vanish2 (i j k l : Fin m) (h1 : ¬(i=k ∧ j=l)) (h2 : ¬(i=l ∧ j=k)) : total i j k l = 0 := by
  by_cases hi : i=k ∨ i=l
  · have h : (j ≠ k ∧ j ≠ l) ∨ (k ≠ i ∧ k ≠ j) ∨ (l ≠ i ∧ l ≠ j) := by grind
    rcases h with h|h|h
    · have ht : total i j k l = total j i k l := by unfold total mono4; simp only [mul_comm (flat _ i) (flat _ j)]
      rw [ht,vanish _ _ _ _ h.1 h.2]
    · rw [total_star,vanish _ _ _ _ h.1 h.2,star_zero]
    · have ht : total k l i j = total l k i j := by unfold total mono4; simp only [mul_comm (flat _ k) (flat _ l)]
      rw [total_star,ht,vanish _ _ _ _ h.1 h.2,star_zero]
  · exact vanish _ _ _ _ (not_or.mp hi).1 (not_or.mp hi).2

def avg (m : ℕ) (f : V m → ℂ) :=
  ((Fintype.card (Phase m) : ℂ)⁻¹ * ∑ s : Phase m, f (flat s)) + ∑ i, f (Pi.single i 1)

theorem total_diag (i j : Fin m) : total i j i j = (Fintype.card (Phase m) : ℂ) := by
  have h : ∀ s : Phase m, mono4 i j i j (flat s) = 1 := by
    intro s
    unfold mono4 flat
    rw [star_mul]
    calc
      _ = (star (root (s i))*root (s i))*(star (root (s j))*root (s j)) := by ring
      _ = _ := by rw [root_norm,root_norm,one_mul]
  simp [total,h]

theorem avg_mono (i j k l : Fin m) : avg m (mono4 i j k l) =
    (if i=k ∧ j=l then 1 else 0) + (if i=l ∧ j=k then 1 else 0) := by
  have h : ∑ a, mono4 i j k l (Pi.single a 1) = mono4 i j k l (Pi.single i 1) := by
    apply Finset.sum_eq_single i
    · intro a _ ha
      simp [mono4, Pi.single_apply,Ne.symm ha]
    · simp
  unfold avg
  rw [h]
  change (Fintype.card (Phase m) : ℂ)⁻¹ * total i j k l + _ = _
  have hpos : (Fintype.card (Phase m) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases h1 : i=k ∧ j=l
  · obtain ⟨rfl,rfl⟩ := h1
    rw [total_diag,inv_mul_cancel₀ hpos]
    by_cases hj : i=j <;> simp [mono4,hj,eq_comm]
  by_cases h2 : i=l ∧ j=k
  · obtain ⟨rfl,rfl⟩ := h2
    have h3 : total i j j i = total i j i j := by
      unfold total mono4; simp only [mul_comm (flat _ j) (flat _ i)]
    rw [h3,total_diag,inv_mul_cancel₀ hpos]
    have hj : j ≠ i := by grind
    simp [mono4,hj,Ne.symm hj]
  rw [vanish2 _ _ _ _ h1 h2,ite_eq_right h1,ite_eq_right h2]
  by_cases hj : j=i
  · by_cases hk : k=i
    · have hl : l ≠ i := by grind
      simp [mono4,Pi.single_apply,hl]
    · simp [mono4,Pi.single_apply,hk]
  · simp [mono4,Pi.single_apply,hj]

#print axioms avg_mono
end Fourth

namespace Fourth

theorem avg_sum {ι : Type} [Fintype ι] (f : V m → ι → ℂ) :
    avg m (fun x => ∑ i, f x i) = ∑ i, avg m (fun x => f x i) := by
  unfold avg
  rw [Finset.sum_comm,Finset.mul_sum,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

theorem avg_mul (a : ℂ) (f : V m → ℂ) :
    avg m (fun x => a * f x) = a * avg m f := by
  unfold avg
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem avg_mono_le {f g : V m → ℂ} (h : ∀ x, (f x).re ≤ (g x).re) :
    (avg m f).re ≤ (avg m g).re := by
  unfold avg
  have he : (Fintype.card (Phase m) : ℂ)⁻¹ = (((Fintype.card (Phase m) : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [he]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,
    sub_zero,Complex.re_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h _) (by positivity))
    (Finset.sum_le_sum fun i _ => h _)

def form (A : Idx m m → ℂ) (x : V m) := ∑ i, A i * (x i.1 * x i.2)

def energy (z : ℂ) := z * star z

theorem energy_star (z : ℂ) : energy (star z) = energy z := by
  simp only [energy,star_star,mul_comm]

theorem energy_re (z : ℂ) : (energy z).re = ‖z‖^2 := by
  rw [energy,mul_comm,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

theorem form_avg (A : Idx m m → ℂ) :
    avg m (fun x => energy (form A x)) = ∑ i, A i * (star (A i) + star (A i.swap)) := by
  have he : ∀ x, energy (form A x) = ∑ i : Idx m m, ∑ j : Idx m m,
      (A i * star (A j))*mono4 i.1 i.2 j.1 j.2 x := by
    intro x
    unfold energy form
    rw [star_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold mono4
    rw [star_mul]
    ring
  simp only [he, avg_sum, avg_mul, avg_mono]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  have h : ∀ k : Idx m m, (i=k.1 ∧ j=k.2) ↔ (i,j)=k := by intro k; simp [Prod.ext_iff]
  have h' : ∀ k : Idx m m, (i=k.2 ∧ j=k.1) ↔ (j,i)=k := by intro k; simp [Prod.ext_iff,and_comm]
  simp only [h,h',mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte,Prod.swap]

theorem form_iso (A : Idx m m → ℂ) :
    2 * avg m (fun x => energy (form A x)) = ∑ i : Idx m m, energy (A i + A i.swap) := by
  let f := fun i : Idx m m => A i * (star (A i) + star (A i.swap))
  have hs : ∑ i : Idx m m, f i.swap = ∑ i, f i := Equiv.sum_comp (Equiv.prodComm _ _) f
  rw [form_avg,two_mul]
  change (∑ i, f i) + ∑ i, f i = _
  rw [← hs, hs]
  calc
    _ = (∑ i, f i) + ∑ i : Idx m m, f i.swap := by rw [hs]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [f,Prod.swap_swap,energy,star_add]
      ring

theorem psd_moment (M : Local m) :
    avg m (fun x => (star x ⬝ᵥ M *ᵥ x)^2) = M.trace^2+(M*M).trace := by
  have ex : ∀ x : V m, (star x ⬝ᵥ M *ᵥ x)^2 =
      ∑ i, ∑ j, ∑ k, ∑ l, (M i j*M k l)*mono4 j l i k x := by
    intro x
    have he : star x ⬝ᵥ M *ᵥ x = ∑ i, ∑ j, star (x i) * M i j * x j := by
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply,Finset.mul_sum,mul_assoc]
    rw [sq, he, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold mono4
    rw [star_mul]
    ring
  simp only [ex, avg_sum, avg_mul, avg_mono]
  simp only [mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,ite_and,
    Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  simp [← Finset.mul_sum,← Finset.sum_mul,sq]

theorem psd_moment_le {M : Local m} (hp : M.PosSemidef) :
    (avg m (fun x => (star x ⬝ᵥ M *ᵥ x)^2)).re ≤ 2*M.trace.re^2 := by
  have ht := (psd_loss hp).trace_nonneg
  rw [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul] at ht
  have hh := (Complex.nonneg_iff.mp ht).1
  have hi := (Complex.nonneg_iff.mp hp.trace_nonneg).2
  rw [psd_moment,Complex.add_re,sq (M.trace),Complex.mul_re,← hi] 
  rw [Complex.sub_re,Complex.mul_re,← hi] at hh
  linarith

#print axioms form_iso
#print axioms psd_moment_le
end Fourth

namespace Fourth

def antiForm (A : Idx m m → ℂ) (x : V m) := ∑ i, A i * star (x i.1 * x i.2)

theorem anti_iso (A : Idx m m → ℂ) :
    2 * avg m (fun x => energy (antiForm A x)) = ∑ i : Idx m m, energy (A i + A i.swap) := by
  have h : ∀ x, antiForm A x = star (form (star A) x) := by
    intro x
    unfold antiForm form
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.star_apply, star_mul (star (A i)),star_star,mul_comm]
  simp only [h,energy_star,form_iso,Pi.star_apply,← star_add]

def twoForm (A : Idx m m → Idx m m → ℂ) (x y : V m) :=
  antiForm (fun i => form (A i) y) x

theorem two_iso (A : Idx m m → Idx m m → ℂ) :
    4 * avg m (fun y => avg m (fun x => energy (twoForm A x y))) =
      ∑ i : Idx m m, ∑ j : Idx m m, energy (A i j + A i.swap j + (A i j.swap + A i.swap j.swap)) := by
  have h0 : ∀ g : V m → ℂ, 4*avg m g = 2*avg m (fun y => 2*g y) := by
    intro g; rw [avg_mul];ring
  have h : ∀ i j : Idx m m, ∀ y, form (A i) y + form (A j) y =
      form (fun k => A i k + A j k) y := by
    intro i j y
    simp only [form,add_mul,Finset.sum_add_distrib]
  rw [h0]
  simp only [twoForm,anti_iso,h,avg_sum]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => form_iso _

def minor2 (Z : Local n) (p q : Idx n n) := Z p.1 q.1 * Z p.2 q.2 - Z p.1 q.2 * Z p.2 q.1

theorem minor_iso (Z : Local n) :
    (∑ p, ∑ q, energy (minor2 Z p q)) =
      2*((Z*Zᴴ).trace^2-((Z*Zᴴ)*(Z*Zᴴ)).trace) := by
  let f := fun (p q : Idx n n) => Z p.1 q.1 * Z p.2 q.2
  have he : ∀ p q, energy (minor2 Z p q) =
      energy (f p q) + energy (f p q.swap) -
      (f p q * star (f p q.swap) + f p q.swap * star (f p q)) := by
    intro p q
    simp only [energy,minor2,f,Prod.swap,star_sub];ring
  have h1 : ∀ p, ∑ q : Idx n n, energy (f p q.swap) = ∑ q, energy (f p q) := by
    intro p
    exact Equiv.sum_comp (Equiv.prodComm _ _) fun q => energy (f p q)
  have h2 : ∀ p, ∑ q : Idx n n, f p q.swap * star (f p q) =
      ∑ q : Idx n n, f p q * star (f p q.swap) := by
    intro p
    exact Equiv.sum_comp (Equiv.prodComm _ _) fun q : Idx n n => f p q * star (f p q.swap)
  have ha : ∀ p, ∑ q, energy (f p q) = (Z*Zᴴ) p.1 p.1 * (Z*Zᴴ) p.2 p.2 := by
    intro p
    rw [Fintype.sum_prod_type,Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [f,energy,star_mul,Matrix.conjTranspose_apply]
    ring
  have hb : ∀ p, ∑ q : Idx n n, f p q * star (f p q.swap) =
      (Z*Zᴴ) p.1 p.2 * (Z*Zᴴ) p.2 p.1 := by
    intro p
    rw [Fintype.sum_prod_type,Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [f,Prod.swap,star_mul,Matrix.conjTranspose_apply]
    ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,h1,h2,ha,hb]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  have ht : ((Z*Zᴴ)*(Z*Zᴴ)).trace = ∑ i, ∑ j, (Z*Zᴴ) i j * (Z*Zᴴ) j i := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [ht]
  simp only [← Finset.mul_sum,← Finset.sum_mul, Matrix.trace,Matrix.diag_apply]
  ring

theorem minor_bound {W : Mat m n} (hw : BlockPositive W) (x y : V m) :
    (∑ p, ∑ q, energy (minor2 (blockXY W x y) p q)).re ≤ (star x ⬝ᵥ quadLoss W y *ᵥ x).re^2 := by
  have h := block_wedge_bound hw x y
  let Z := blockXY W x y
  have hi := (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose Z).trace_nonneg).2
  rw [minor_iso]
  change (2*((Z*Zᴴ).trace^2-((Z*Zᴴ)*(Z*Zᴴ)).trace)).re ≤ _
  have hr : ((Z*Zᴴ).trace^2).re = (Z*Zᴴ).trace.re^2 := by
    rw [sq,Complex.mul_re,← hi,zero_mul,sub_zero,sq]
  rw [Complex.mul_re, Complex.sub_re,hr]
  norm_num
  exact h

theorem minor_avg_bound {W : Mat m n} (hw : Witness W) :
    (avg m (fun y => avg m (fun x => ∑ p, ∑ q, energy (minor2 (blockXY W x y) p q)))).re ≤
      4*deficit W^2 := by
  have hx : ∀ y, (avg m (fun x => ∑ p, ∑ q, energy (minor2 (blockXY W x y) p q))).re ≤
      (2*(star y ⬝ᵥ defectA W *ᵥ y)^2 : ℂ).re := by
    intro y
    have h := psd_moment_le (quadLoss_psd hw.1 y)
    rw [quadLoss_trace hw] at h
    have him := (Complex.nonneg_iff.mp ((defectA_psd hw).dotProduct_mulVec_nonneg y)).2
    rw [Complex.mul_re, sq, Complex.mul_re, ← him]
    norm_num
    rw [← sq]
    apply le_trans _ h
    apply avg_mono_le
    intro x
    have h0 := (Complex.nonneg_iff.mp ((quadLoss_psd hw.1 y).dotProduct_mulVec_nonneg x)).2
    rw [sq,Complex.mul_re, ← h0, zero_mul, sub_zero, ← sq]
    exact minor_bound hw.1 x y
  have h := avg_mono_le (f := fun y => avg m (fun x => ∑ p, ∑ q, energy (minor2 (blockXY W x y) p q)))
    (g := fun y => 2*(star y ⬝ᵥ defectA W *ᵥ y)^2) hx
  rw [avg_mul,Complex.mul_re] at h
  norm_num at h
  have h1 := psd_moment_le (defectA_psd hw)
  rw [defectA_trace hw] at h1
  linarith

#print axioms minor_avg_bound
end Fourth

namespace Fourth

def coeff (W : Mat m n) (p q : Idx n n) (i j : Idx m m) :=
  W (i.1,p.1) (j.1,q.1) * W (i.2,p.2) (j.2,q.2) -
  W (i.1,p.1) (j.1,q.2) * W (i.2,p.2) (j.2,q.1)

theorem block_entry (W : Mat m n) (x y : V m) (a b : Fin n) :
    blockXY W x y a b = ∑ i, ∑ j, star (x i) * W (i,a) (j,b) * y j := by
  unfold blockXY
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,rowEmbed]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single a]
  · simp [mul_ite,Finset.mul_sum,mul_assoc]
  · intro c _ hc
    simp [hc]
  · simp

theorem block_pair (W : Mat m n) (x y : V m) (p q : Idx n n) :
    blockXY W x y p.1 q.1 * blockXY W x y p.2 q.2 =
      twoForm (fun i j => W (i.1,p.1) (j.1,q.1) * W (i.2,p.2) (j.2,q.2)) x y := by
  rw [block_entry,block_entry,Finset.sum_mul]
  simp only [twoForm,antiForm,form,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [star_mul]
  ring

theorem block_minor (W : Mat m n) (x y : V m) (p q : Idx n n) :
    minor2 (blockXY W x y) p q = twoForm (coeff W p q) x y := by
  unfold minor2
  have h := block_pair W x y p q.swap
  simp only [Prod.swap] at h
  rw [block_pair W x y p q, h]
  simp only [twoForm,antiForm,form,coeff,sub_mul,Finset.sum_sub_distrib,Prod.swap]

def symCoeff (W : Mat m n) (p q : Idx n n) (i j : Idx m m) :=
  coeff W p q i j + coeff W p q i.swap j + (coeff W p q i j.swap + coeff W p q i.swap j.swap)

theorem sym_bound {W : Mat m n} (hw : Witness W) :
    (∑ p, ∑ q, ∑ i, ∑ j, energy (symCoeff W p q i j)).re ≤ 16 * deficit W^2 := by
  let T := avg m (fun y => avg m (fun x => ∑ p, ∑ q, energy (minor2 (blockXY W x y) p q)))
  have he : 4*T = ∑ p, ∑ q, ∑ i, ∑ j, energy (symCoeff W p q i j) := by
    unfold T
    simp only [block_minor,avg_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => two_iso (coeff W p q)
  have hh : T.re ≤ 4*deficit W^2 := minor_avg_bound hw
  rw [← he,Complex.mul_re]
  norm_num
  linarith

#print axioms sym_bound
end Fourth
end Lift
end RankThreeEndpoint
