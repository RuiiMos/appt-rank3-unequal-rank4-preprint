import RankThreeEndpoint.WedgeLift

noncomputable section
open Matrix
open scoped ComplexOrder
namespace RankThreeEndpoint
namespace Lift

variable {ι : Type} [Fintype ι]

theorem round_four (C : ι → ℝ) (hn : ∀ i, 0 ≤ C i) (hu : ∀ i, C i ≤ 1)
    (ht : ∑ i, C i = 4) (hc : 39/10 < ∑ i, C i^2) :
    ∃ S : Finset ι, S.card = 4 ∧ 39/10 < ∑ i ∈ S, C i ∧
      (∀ i ∈ S, 9/10 < C i) ∧ ∀ i ∉ S, C i < 1/10 := by
  classical
  let S := Finset.univ.filter fun i => 1/2 < C i
  let w := fun i => if i ∈ S then (1 : ℝ) else 0
  have h : ∀ i, 0 ≤ (2*w i-1)*(w i-C i) ∧
      (2*w i-1)*(w i-C i) ≤ 2*(C i-C i^2) ∧
      2*(C i^2-w i*C i) ≤ C i-w i := by
    intro i
    by_cases hi : 1/2 < C i
    · simp only [w, S, Finset.mem_filter, Finset.mem_univ, hi, and_self, ↓reduceIte]
      refine ⟨by linarith [hu i],?_,?_⟩ <;> nlinarith [hu i]
    · simp only [w, S, Finset.mem_filter, Finset.mem_univ, hi, and_false, ↓reduceIte]
      refine ⟨by linarith [hn i],?_,?_⟩ <;> nlinarith [hn i]
  have hw : (∑ i, w i) = (S.card : ℝ) := by simp [w]
  have hnear : ∀ i, |w i-C i| ≤ 2*(C i-C i^2) := by
    intro i
    refine le_trans (le_of_eq ?_) (h i).2.1
    by_cases h1 : i ∈ S
    · norm_num [w, h1, abs_of_nonneg (sub_nonneg.mpr (hu i))]
    · simp [w, h1, abs_of_nonneg (hn i)]
  have hnear' := (Finset.abs_sum_le_sum_abs (fun i => w i-C i) Finset.univ).trans
    (Finset.sum_le_sum fun i _ => hnear i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,Finset.sum_sub_distrib, hw, ht] at hnear'
  have hcard : S.card = 4 := by
    have h1 : (3:ℝ) < S.card := by linarith [(abs_le.mp hnear').1]
    have h2 : (S.card:ℝ) < 5 := by linarith [(abs_le.mp hnear').2]
    have h1' : 3 < S.card := by exact_mod_cast h1
    have h2' : S.card < 5 := by exact_mod_cast h2
    omega
  have htop := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2.2
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,hw,hcard,ht] at htop
  have he : ∑ i, w i * C i = ∑ i ∈ S, C i := by
    simp [w, ite_mul, Finset.sum_ite_mem]
  rw [he] at htop
  norm_num at htop
  have hi : 39/10 < ∑ i ∈ S, C i := by linarith
  refine ⟨S,hcard,hi,?_,?_⟩
  · intro i hi'
    have hl := Finset.single_le_sum (f := fun j => 1-C j)
      (fun j _ => sub_nonneg.mpr (hu j)) hi'
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard] at hl
    norm_num at hl
    linarith
  · intro i hi'
    have hl := Finset.sum_le_sum_of_subset_of_nonneg
      (f := C) (Finset.subset_univ (insert i S)) (fun j _ _ => hn j)
    rw [Finset.sum_insert hi', ht] at hl
    linarith

theorem close_rank_one_corner {a b c d u v w z : ℝ}
    (ha : 9/10 < a) (hb : 9/10 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha' : a ≤ 1) (hb' : b ≤ 1) (hc' : c ≤ 1) (hd' : d < 1/10)
    (hr : (a-u)*(b-v) = (c-w)*(d-z)) (hm : u^2+v^2+w^2+z^2 < 1/10) : False := by
  have h1 : 71/100 < a*b-c*d := by
    nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb),
      mul_nonneg (sub_nonneg.mpr hc') hd]
  have ht : a^2+b^2+c^2+d^2 ≤ 4 := by nlinarith
  have he : a*v+b*u-c*z-d*w ≤ 2/25*(a^2+b^2+c^2+d^2) + 25/8*(u^2+v^2+w^2+z^2) := by
    linarith [sq_nonneg (4*a-25*v),sq_nonneg (4*b-25*u),
      sq_nonneg (4*c+25*z),sq_nonneg (4*d+25*w)]
  linarith [sq_nonneg (u+v),sq_nonneg (w-z)]

theorem four_term_bound [DecidableEq ι] (f : ι → ℝ) (i j k l : ι)
    (h1 : i ≠ j) (h2 : i ≠ k) (h3 : i ≠ l) (h4 : j ≠ k) (h5 : j ≠ l) (h6 : k ≠ l) :
    f i ^ 2 + f j ^ 2 + f k ^ 2 + f l ^ 2 ≤ ∑ a, f a ^ 2 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => f a ^ 2)
    (Finset.subset_univ ({i,j,k,l} : Finset ι)) (fun a _ _ => sq_nonneg _)
  simpa [h1,h2,h3,h4,h5,h6,add_assoc] using h

theorem rectangle_round {m n : ℕ} (C : Idx m n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hn : ∀ i, 0 ≤ C i) (hu : ∀ i, C i ≤ 1)
    (ht : ∑ i, C i = 4) (hc : 39/10 < ∑ i, C i^2)
    (hd : ∑ i, (C i-u i.1*v i.2)^2 < 1/10) :
    ∃ A : Finset (Fin m), ∃ B : Finset (Fin n), A.card * B.card = 4 ∧
      39/10 < ∑ i ∈ A ×ˢ B, C i := by
  obtain ⟨S,hS,hs,hin,hout⟩ := round_four C hn hu ht hc
  let A := S.image Prod.fst
  let B := S.image Prod.snd
  have hr : S = A ×ˢ B := by
    ext x
    rcases x with ⟨i,j⟩
    rw [Finset.mem_product]
    constructor
    · exact fun h => ⟨Finset.mem_image_of_mem _ h,Finset.mem_image_of_mem _ h⟩
    · rintro ⟨hi,hj⟩
      obtain ⟨⟨r,l⟩,hil,hi'⟩ := Finset.mem_image.mp hi
      obtain ⟨⟨k,s⟩,hkj,hj'⟩ := Finset.mem_image.mp hj
      change r = i at hi'
      change s = j at hj'
      subst r; subst s
      by_contra h
      have hik : i ≠ k := by intro hk; subst k; contradiction
      have hjl : j ≠ l := by intro hl; subst l; contradiction
      have h4 := four_term_bound (fun t => C t-u t.1*v t.2) (i,l) (k,j) (k,l) (i,j)
        (by simp [hik]) (by simp [hik]) (by simp [hjl.symm]) (by simp [hjl])
        (by simp [hik.symm]) (by simp [hik.symm])
      exact close_rank_one_corner (hin _ hil) (hin _ hkj) (hn (k,l)) (hn (i,j))
        (hu _) (hu _) (hu _) (hout _ h) (by ring) (lt_of_le_of_lt h4 hd)
  rw [hr, Finset.card_product] at hS
  rw [hr] at hs
  exact ⟨A,B,hS,hs⟩

#print axioms round_four
#print axioms rectangle_round

variable {m n : ℕ}

theorem pt_herm {E : Mat m n} (he : E.IsHermitian) : (pt E).IsHermitian := by
  apply Matrix.ext
  intro i j
  exact he.apply (i.1,j.2) (j.1,i.2)

theorem diagonal_hs {A : Matrix ι ι ℂ} (ha : A.IsHermitian) :
    (∑ i, (A i i).re^2) ≤ (A*A).trace.re := by
  classical
  change _ ≤ (∑ i, (A*A) i i).re
  rw [Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  have hj : ∀ j, (A i j * A j i).re = ‖A i j‖^2 := by
    intro j
    rw [← ha.apply j i, mul_comm, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Matrix.mul_apply, Complex.re_sum]
  simp only [hj]
  exact (show (A i i).re^2 ≤ ‖A i i‖^2 from by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg (A i i).im]).trans
    (Finset.single_le_sum (f := fun j => ‖A i j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem pt_four_lower {E : Mat m n} (he : E.IsHermitian) :
    ∑ i, (E i i).re ^ 4 ≤ ((pt E * pt E) * (pt E * pt E)).trace.re := by
  have hh := pt_herm he
  have hh' : (pt E * pt E).IsHermitian := by
    change (pt E * pt E)ᴴ = _
    rw [Matrix.conjTranspose_mul, hh.eq]
  apply le_trans _ (diagonal_hs hh')
  apply Finset.sum_le_sum
  intro i _
  have hj : ∀ j, (pt E i j * pt E j i).re = ‖pt E i j‖^2 := by
    intro j
    rw [← hh.apply j i, mul_comm, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [show (E i i).re^4 = ((E i i).re^2)^2 by ring]
  apply pow_le_pow_left₀ (sq_nonneg _)
  rw [Matrix.mul_apply, Complex.re_sum]
  simp only [hj]
  have h : (E i i).re^2 ≤ ‖pt E i i‖^2 := by
    change (E i i).re^2 ≤ ‖E i i‖^2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg (E i i).im]
  exact h.trans (Finset.single_le_sum (f := fun j => ‖pt E i j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem singular_budget {f : ι → ℝ} (hn : ∀ i, 0 ≤ f i) (hm : ∑ i, f i = 4)
    (k : ι) (hk : ∀ i, f i ≤ f k) :
    0 ≤ 4-f k ∧ (∑ i, f i^2) ≤ 4*f k ∧ (∑ i, f i^2) ≤ f k^2+(4-f k)^2 := by
  classical
  have hl := Finset.single_le_sum (f := f) (fun i _ => hn i) (Finset.mem_univ k)
  rw [hm] at hl
  refine ⟨sub_nonneg.mpr hl,?_,?_⟩
  · have he : ∀ i, f i^2 ≤ f i*f k := fun i => by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hk i) (hn i)
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
    rw [← Finset.sum_mul,hm] at h
    exact h
  · have ha : ∑ i ∈ Finset.univ.erase k, f i = 4-f k := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k),hm]
    have hb : ∑ i ∈ Finset.univ.erase k, f i^2 ≤ ∑ i ∈ Finset.univ.erase k, f i*(4-f k) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [sq, ← ha]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := f) (fun i _ => hn i) hi) (hn i)
    rw [← Finset.sum_mul,ha,Finset.sum_erase_eq_sub (Finset.mem_univ k)] at hb
    linarith

theorem diagonal_bridge (C : ι → ℝ) (w : ι → ℝ) (x : ℝ) (hw : ∑ i, w i ^ 2 = 4-x)
    (hC : ∑ i, C i*w i = 4-x) (hn : ∀ i, 0 ≤ C i) (hu : ∀ i, C i ≤ 1)
    (ht : ∑ i, C i = 4) :
    4-x ≤ ∑ i, C i ^ 2 ∧ (∑ i, (C i-w i)^2) ≤ x ∧
    (4-x)^3/16 ≤ ∑ i, C i ^ 4 := by
  have hv : ∑ i, (C i-w i)^2 = (∑ i, C i^2) - (4-x) := by
    simp only [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hC, hw]
    ring
  have hl : 4-x ≤ ∑ i, C i ^ 2 := by
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (C i - w i))]
  have h0 : 0 ≤ 4-x := by rw [← hw]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : ∑ i, C i^2 ≤ 4 := by
    rw [← ht]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [hn i, hu i]
  exact ⟨hl, by linarith, by linarith [holder_four hn ht, pow_le_pow_left₀ h0 hl 3]⟩

#print axioms pt_four_lower
#print axioms diagonal_bridge

open scoped Kronecker

def flipStar (x : Idx n n → ℂ) : Idx n n → ℂ := fun i => star (x i.swap)

def unvec (x : Idx n n → ℂ) : Local n := fun i j => x (i,j)

theorem realign_flip {E : Mat m n} (he : E.IsHermitian) (x : Idx n n → ℂ) :
    realign E *ᵥ flipStar x = flipStar (realign E *ᵥ x) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, flipStar, star_sum, star_mul]
  refine Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ ?_
  rintro ⟨j,k⟩
  change E (i.1,j) (i.2,k) * star (x (k,j)) = star (x (k,j)) * star (E (i.2,k) (i.1,j))
  rw [he.apply, mul_comm]

theorem realign_adj_flip {E : Mat m n} (he : E.IsHermitian) (x : Idx m m → ℂ) :
    (realign E)ᴴ *ᵥ flipStar x = flipStar ((realign E)ᴴ *ᵥ x) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, flipStar, star_sum, star_mul]
  refine Fintype.sum_equiv (Equiv.prodComm (Fin m) (Fin m)) _ _ ?_
  rintro ⟨j,k⟩
  change star (E (j,i.1) (k,i.2)) * star (x (k,j)) = star (x (k,j)) * star (star (E (k,i.2) (j,i.1)))
  rw [he.apply, star_star, mul_comm]

theorem fixed_top {E : Mat m n} (he : E.IsHermitian) (t : ℝ) (x : Idx n n → ℂ) (hx : x ≠ 0)
    (hlam : ((realign E)ᴴ * realign E) *ᵥ x = (t : ℂ) • x) :
    ∃ y : Idx n n → ℂ, y ≠ 0 ∧ flipStar y = y ∧
      ((realign E)ᴴ * realign E) *ᵥ y = (t : ℂ) • y := by
  have hf : ((realign E)ᴴ * realign E) *ᵥ flipStar x = (t : ℂ) • flipStar x := by
    rw [← Matrix.mulVec_mulVec, realign_flip he, realign_adj_flip he, Matrix.mulVec_mulVec,hlam]
    funext i
    simp [flipStar]
  by_cases h : x + flipStar x = 0
  · have hneg : flipStar x = -x := eq_neg_of_add_eq_zero_right h
    refine ⟨Complex.I • x, smul_ne_zero Complex.I_ne_zero hx, ?_, ?_⟩
    · funext i
      change star (Complex.I * x i.swap) = Complex.I * x i
      have hi : star (x i.swap) = -x i := congrFun hneg i
      rw [star_mul, hi, Complex.star_def, Complex.conj_I, neg_mul_neg, mul_comm]
    · rw [Matrix.mulVec_smul, hlam, smul_comm]
  · refine ⟨x + flipStar x,h,?_,?_⟩
    · funext i
      simp [flipStar,add_comm]
    · rw [Matrix.mulVec_add,hlam,hf,smul_add]

theorem normalized_fixed {E : Mat m n} (he : E.IsHermitian) (t : ℝ) (x : Idx n n → ℂ)
    (hx : x ≠ 0) (hlam : ((realign E)ᴴ * realign E) *ᵥ x = (t : ℂ) • x) :
    ∃ y : Idx n n → ℂ, star y ⬝ᵥ y = 1 ∧ flipStar y = y ∧
      ((realign E)ᴴ * realign E) *ᵥ y = (t : ℂ) • y := by
  obtain ⟨y,hy,hf,heig⟩ := fixed_top he t x hx hlam
  let d := ∑ i, ‖y i‖^2
  have hd : 0 < d := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    intro hz
    apply hy
    funext i
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg ‖y i‖)).mp hz.symm i (Finset.mem_univ _)))
  have ht : star y ⬝ᵥ y = (d : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', d,
      Complex.ofReal_sum, Complex.ofReal_pow]
  let a := (Real.sqrt d)⁻¹
  refine ⟨(a : ℂ) • y, ?_, ?_, ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, ht, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← sq, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul]
    unfold a
    rw [inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne', Complex.ofReal_one]
  · funext i
    have hi : star (y i.swap) = y i := congrFun hf i
    change star ((a : ℂ) * y i.swap) = (a : ℂ) * y i
    rw [star_mul, hi, Complex.star_def, Complex.conj_ofReal, mul_comm]
  · rw [Matrix.mulVec_smul, heig, smul_comm]

theorem unvec_hs (x : Idx n n → ℂ) :
    ((unvec x)ᴴ * unvec x).trace = star x ⬝ᵥ x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    unvec, dotProduct, Pi.star_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem realign_pairing (E : Mat m n) (x : Idx n n → ℂ) (y : Idx m m → ℂ) (hf : flipStar x = x) :
    ((unvec y ⊗ₖ (unvec x)ᵀ)ᴴ * E).trace = star y ⬝ᵥ (realign E *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, unvec, dotProduct, Pi.star_apply,
    Fintype.sum_prod_type, Matrix.mulVec, realign, Finset.mul_sum, star_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (i j : Fin m) =>
    ∑ a : Fin n, ∑ b : Fin n, star (y (i,j)) * (E (i,a) (j,b) * x (a,b)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have he : star (x (b,a)) = x (a,b) := congrFun hf (a,b)
  rw [he]
  ring

#print axioms normalized_fixed

theorem hermitian_schmidt_pair {E : Mat m n} (he : E.IsHermitian) (t : ℝ)
    (x : Idx n n → ℂ) (hx : x ≠ 0)
    (hlam : ((realign E)ᴴ * realign E) *ᵥ x = (t : ℂ) • x) :
    ∃ A : Local m, ∃ B : Local n, A.IsHermitian ∧ B.IsHermitian ∧
      (A*A).trace = (t : ℂ) ∧ (B*B).trace = 1 ∧ ((A ⊗ₖ B)*E).trace = (t : ℂ) := by
  obtain ⟨v,hv,hf,hlv⟩ := normalized_fixed he t x hx hlam
  let y := realign E *ᵥ v
  let A := unvec y
  let B := (unvec v)ᵀ
  have hfy : flipStar y = y := by
    unfold y
    rw [← realign_flip he, hf]
  have hA : A.IsHermitian := by
    apply Matrix.ext
    intro i j
    exact congrFun hfy (i,j)
  have hB : B.IsHermitian := by
    apply Matrix.ext
    intro i j
    exact congrFun hf (j,i)
  have hy : star y ⬝ᵥ y = (t : ℂ) := by
    unfold y
    rw [Matrix.star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, hlv,
      dotProduct_smul, hv, smul_eq_mul, mul_one]
  refine ⟨A,B,hA,hB,?_,?_,?_⟩
  · have h := unvec_hs y
    rw [show (unvec y)ᴴ = unvec y from hA.eq, hy] at h
    exact h
  · have h := unvec_hs v
    have hh : (unvec v)ᴴ = unvec v := by
      apply Matrix.ext
      intro i j
      exact congrFun hf (i,j)
    rw [hh, hv] at h
    unfold B
    rw [← Matrix.transpose_mul, Matrix.trace_transpose]
    exact h
  · have h := realign_pairing E v y hf
    change ((A ⊗ₖ B)ᴴ * E).trace = star y ⬝ᵥ y at h
    rw [Matrix.conjTranspose_kronecker,hA.eq,hB.eq,hy] at h
    exact h

theorem hs_eigenvalues [DecidableEq ι] {A : Matrix ι ι ℂ} (ha : A.IsHermitian) :
    (A*A).trace.re = ∑ i, ha.eigenvalues i ^ 2 := by
  let D := diagonal (RCLike.ofReal ∘ ha.eigenvalues : ι → ℂ)
  let U := ha.eigenvectorUnitary
  have hu : star U.val * U.val = 1 := U.property.1
  have he : A = U.val * D * star U.val := ha.spectral_theorem
  have h : (A*A).trace = (D*D).trace := by
    calc
      _ = ((U.val * D * star U.val) * (U.val * D * star U.val)).trace :=
        congrArg (fun M => (M*M).trace) he
      _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U.val) U.val, hu, Matrix.one_mul,
          Matrix.trace_mul_comm U.val, Matrix.mul_assoc, Matrix.mul_assoc, hu,
          Matrix.mul_one]
  rw [h]
  unfold D
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  simp [sq, Complex.mul_re]

theorem gram_trace (E : Mat m n) (he : E.IsHermitian) :
    ((realign E)ᴴ * realign E).trace = (E*E).trace := by
  rw [show (E*E).trace = (Eᴴ*E).trace by rw [he.eq]]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    realign,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem leading_factors {E : Mat m n} (he : E.IsHermitian) (hp : E*E=E) (ht : E.trace = 4) :
    ∃ (x : ℝ) (A : Local m) (B : Local n), A.IsHermitian ∧ B.IsHermitian ∧
      (A*A).trace = ((4-x : ℝ) : ℂ) ∧ (B*B).trace = 1 ∧
      ((A ⊗ₖ B)*E).trace = ((4-x : ℝ) : ℂ) ∧ 0 ≤ x ∧
      let T := ((realign E * (realign E)ᴴ) * (realign E * (realign E)ᴴ)).trace.re
      T ≤ 4*(4-x) ∧ T ≤ (4-x)^2+x^2 := by
  let G := (realign E)ᴴ * realign E
  have hg : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have htr : G.trace = 4 := by unfold G; rw [gram_trace E he,hp,ht]
  have hs : ∑ i, hg.1.eigenvalues i = 4 := by
    have eq := congrArg Complex.re (hg.1.trace_eq_sum_eigenvalues.symm.trans htr)
    simpa [Complex.re_sum] using eq
  have hn : (Finset.univ : Finset (Idx n n)).Nonempty := by
    by_contra! h
    rw [h, Finset.sum_empty] at hs
    norm_num at hs
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ hg.1.eigenvalues hn
  obtain ⟨h0,h1,h2⟩ := singular_budget hg.eigenvalues_nonneg hs k (fun i => hk i (Finset.mem_univ i))
  let v : Idx n n → ℂ := hg.1.eigenvectorBasis k
  have hv : v ≠ 0 := by
    intro h
    have hu := hg.1.star_eigenvectorUnitary_mulVec k
    change star _ *ᵥ v = _ at hu
    rw [h, Matrix.mulVec_zero] at hu
    have hi := congrFun hu k
    simp at hi
  have hl : G *ᵥ v = (hg.1.eigenvalues k : ℂ) • v := by
    simpa only [v, Complex.coe_smul] using hg.1.mulVec_eigenvectorBasis k
  obtain ⟨A,B,hA,hB,h1',h2',h3'⟩ := hermitian_schmidt_pair he _ v hv hl
  refine ⟨4-hg.1.eigenvalues k,A,B,hA,hB,?_,h2',?_,h0,?_⟩
  · rw [sub_sub_cancel]; exact h1'
  · rw [sub_sub_cancel]; exact h3'
  · dsimp only
    have h : ((realign E * (realign E)ᴴ) * (realign E * (realign E)ᴴ)).trace =
        (G*G).trace := by
      unfold G
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (realign E)]
      simp only [Matrix.mul_assoc]
    rw [h, hs_eigenvalues hg.1, sub_sub_cancel]
    exact ⟨h1,h2⟩

#print axioms leading_factors

def loc (U : Local m) (V : Local n) := U ⊗ₖ V

theorem loc_mul (U U' : Local m) (V V' : Local n) :
    loc U V * loc U' V' = loc (U*U') (V*V') := (Matrix.mul_kronecker_mul _ _ _ _).symm

theorem loc_sandwich (E : Mat m n) (A C : Local m) (B D : Local n) :
    pt (loc A B * E * loc C D) = loc A Dᵀ * pt E * loc C Bᵀ := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  simp only [pt, loc, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem pt_four_rotate (E : Mat m n) (U : Matrix.unitaryGroup (Fin m) ℂ)
    (V : Matrix.unitaryGroup (Fin n) ℂ) :
    let F := loc U.valᴴ V.valᴴ * E * loc U.val V.val
    ((pt F * pt F)*(pt F * pt F)).trace = ((pt E * pt E)*(pt E * pt E)).trace := by
  dsimp only
  have hu : U.val*U.valᴴ = 1 := U.property.2
  have hv : V.val*V.valᴴ = 1 := V.property.2
  let J := loc U.val (V.valᴴ)ᵀ
  let K := loc U.valᴴ V.valᵀ
  have he : J*K = 1 := by
    unfold J K
    rw [loc_mul, ← Matrix.transpose_mul, hu,hv, Matrix.transpose_one]
    exact Matrix.one_kronecker_one
  have h : ∀ A B : Mat m n, (K*A*J)*(K*B*J) = K*(A*B)*J := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J K, he, Matrix.one_mul]
  rw [loc_sandwich]
  change ((K*pt E*J*(K*pt E*J))*(K*pt E*J*(K*pt E*J))).trace = _
  rw [h,h,Matrix.trace_mul_cycle,he,Matrix.one_mul]

theorem loc_diag_pair {A : Local m} {B : Local n} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (E : Mat m n) :
    let K := loc ha.eigenvectorUnitary.val hb.eigenvectorUnitary.val
    let F := Kᴴ * E * K
    ((A ⊗ₖ B)*E).trace.re = ∑ i : Idx m n, (F i i).re * (ha.eigenvalues i.1 * hb.eigenvalues i.2) := by
  let K := loc ha.eigenvectorUnitary.val hb.eigenvectorUnitary.val
  let D := diagonal (fun i : Idx m n =>
    (ha.eigenvalues i.1 : ℂ) * (hb.eigenvalues i.2 : ℂ))
  have hd : A ⊗ₖ B = K*D*Kᴴ := by
    let Da := diagonal (RCLike.ofReal ∘ ha.eigenvalues : Fin m → ℂ)
    let Db := diagonal (RCLike.ofReal ∘ hb.eigenvalues : Fin n → ℂ)
    have h1 : A = ha.eigenvectorUnitary.val * Da * ha.eigenvectorUnitary.valᴴ := ha.spectral_theorem
    have h2 : B = hb.eigenvectorUnitary.val * Db * hb.eigenvectorUnitary.valᴴ := hb.spectral_theorem
    have h3 := congrArg₂ (fun U V => U ⊗ₖ V) h1 h2
    simp only [Matrix.mul_kronecker_mul] at h3
    unfold K loc D
    rw [Matrix.conjTranspose_kronecker]
    unfold Da Db at h3
    rw [Matrix.diagonal_kronecker_diagonal] at h3
    exact h3
  dsimp only
  rw [hd, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm K,
    Matrix.mul_assoc, Matrix.trace_mul_comm D]
  change (∑ i, ((Kᴴ*E*K)*D) i i).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold D
  rw [Matrix.mul_diagonal, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,sub_zero]

theorem proj_diag {E : Mat m n} (he : E.IsHermitian) (hp : E*E=E) (i : Idx m n) :
    0 ≤ (E i i).re ∧ (E i i).re ≤ 1 := by
  have h1 := Matrix.posSemidef_conjTranspose_mul_self E
  have h2 := Matrix.posSemidef_conjTranspose_mul_self (1-E)
  rw [he.eq, hp] at h1
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, he.eq, sub_mul, one_mul,
    mul_sub, mul_one, hp, sub_self, sub_zero] at h2
  have h := (Complex.nonneg_iff.mp (h2.diag_nonneg (i := i))).1
  rw [Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re,sub_nonneg] at h
  exact ⟨(Complex.nonneg_iff.mp h1.diag_nonneg).1,h⟩

#print axioms loc_diag_pair
#print axioms pt_four_rotate

def nearRectangle (E : Mat m n) : Prop :=
  ∃ (U : Matrix.unitaryGroup (Fin m) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Finset (Fin m)) (B : Finset (Fin n)), A.card * B.card = 4 ∧
    39/10 < ∑ i ∈ A ×ˢ B, (((loc U.val V.val)ᴴ * E * loc U.val V.val) i i).re

theorem projector_geometry {E : Mat m n} (he : E.IsHermitian) (hp : E*E=E) (ht : E.trace = 4) :
    ∃ x T U : ℝ, 0 ≤ x ∧ T-U = 2*(wedgeReturn E).re ∧ T ≤ 4*(4-x) ∧
      T ≤ (4-x)^2+x^2 ∧ (4-x)^3/16 ≤ U ∧ 0 ≤ U ∧ (x < 1/10 → nearRectangle E) := by
  obtain ⟨x,A,B,ha,hb,ha2,hb2,hpair,hx,hT⟩ := leading_factors he hp ht
  let L := ha.eigenvectorUnitary
  let R := hb.eigenvectorUnitary
  let K := loc L.val R.val
  let F := Kᴴ*E*K
  let C := fun i => (F i i).re
  let w := fun i : Idx m n => ha.eigenvalues i.1 * hb.eigenvalues i.2
  have hk : K*Kᴴ = 1 := by
    have hl : L.val*L.valᴴ = 1 := L.property.2
    have hr : R.val*R.valᴴ = 1 := R.property.2
    unfold K loc
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hl,hr]
    exact Matrix.one_kronecker_one
  have hf : F.IsHermitian := isHermitian_conjTranspose_mul_mul K he
  have hf2 : F*F=F := by
    unfold F
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc K Kᴴ, hk, Matrix.one_mul, ← Matrix.mul_assoc E E,hp]
  have hc1 : ∑ i, C i = 4 := by
    unfold C
    rw [← Complex.re_sum]
    change F.trace.re = 4
    unfold F
    rw [Matrix.trace_mul_cycle,hk,Matrix.one_mul,ht]
    norm_num
  have hc2 : ∑ i, C i * w i = 4-x := by
    have hh := loc_diag_pair ha hb E
    rw [hpair,Complex.ofReal_re] at hh
    exact hh.symm
  have hw : ∑ i, w i ^ 2 = 4-x := by
    have hl := hs_eigenvalues ha
    have hr := hs_eigenvalues hb
    rw [ha2,Complex.ofReal_re] at hl
    rw [hb2,Complex.one_re] at hr
    simp only [w,Fintype.sum_prod_type,mul_pow, ← Finset.mul_sum,
      ← hr, ← hl,mul_one]
  have hn : ∀ i, 0 ≤ C i := fun i => (proj_diag hf hf2 i).1
  have hu : ∀ i, C i ≤ 1 := fun i => (proj_diag hf hf2 i).2
  obtain ⟨hlow,hclose,h4⟩ := diagonal_bridge C w x hw hc2 hn hu hc1
  let T := ((realign E * (realign E)ᴴ) * (realign E * (realign E)ᴴ)).trace.re
  let U := ((pt E * pt E) * (pt E * pt E)).trace.re
  have hU : ∑ i, C i^4 ≤ U := by
    have hh := pt_four_rotate E L R
    have h0 : ((pt F * pt F)*(pt F * pt F)).trace = ((pt E * pt E)*(pt E * pt E)).trace := by
      unfold F K loc
      rw [Matrix.conjTranspose_kronecker]
      exact hh
    unfold U
    rw [← h0]
    exact pt_four_lower hf
  refine ⟨x,T,U,hx,?_,hT.1,hT.2,h4.trans hU,?_,?_⟩
  · have hh := congrArg Complex.re (quartic_realignment he)
    norm_num [Complex.mul_re] at hh
    exact hh.symm
  · exact (Finset.sum_nonneg fun _ _ => by positivity).trans hU
  · intro hsmall
    obtain ⟨a,b,hab,hval⟩ := rectangle_round C ha.eigenvalues hb.eigenvalues hn hu hc1
      (by linarith) (lt_of_le_of_lt hclose hsmall)
    exact ⟨L,R,a,b,hab,hval⟩

theorem near_of_return {E : Mat m n} (he : E.IsHermitian) (hp : E*E=E) (ht : E.trace = 4)
    (hret : 6-(wedgeReturn E).re < 24/100) : nearRectangle E := by
  obtain ⟨x,T,U,hx,heq,hT,hT2,hU,hU0,h⟩ := projector_geometry he hp ht
  exact h (quartic_concentration hx hret (by linarith : T-U = 12-2*(6-(wedgeReturn E).re))
    hT hT2 hU hU0)

#print axioms projector_geometry
#print axioms near_of_return

def gap (W : Mat m n) := W.trace.re^2 - (W*W).trace.re

theorem gap_cycle (A B : Mat m n) : gap (A*B) = gap (B*A) := by
  unfold gap
  rw [Matrix.trace_mul_comm A B]
  have h : (A*B*(A*B)).trace = (B*A*(B*A)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm A]
    simp only [Matrix.mul_assoc]
  rw [h]

theorem gap_swap (W : Mat m n) : gap (swapSides W) = gap W := by
  have he : swapSides W * swapSides W = swapSides (W*W) :=
    Matrix.submatrix_mul_equiv W W _ (Equiv.prodComm _ _) _
  unfold gap
  rw [he,swapSides_trace,swapSides_trace]

theorem loc_prod (A : Local m) (B : Local n) (x : V m) (y : V n) :
    loc A B *ᵥ prodVec x y = prodVec (A *ᵥ x) (B *ᵥ y) := by
  funext i
  simp only [loc,Matrix.mulVec,dotProduct,prodVec,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem local_bp {W : Mat m n} (hw : BlockPositive W) (A : Local m) (B : Local n) :
    BlockPositive ((loc A B)ᴴ * W * loc A B) := by
  refine ⟨Matrix.isHermitian_conjTranspose_mul_mul _ hw.1, ?_⟩
  intro x y
  have h := hw.2 (A *ᵥ x) (B *ᵥ y)
  rw [← loc_prod, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at h
  exact h

theorem swap_bp {W : Mat m n} (hw : BlockPositive W) : BlockPositive (swapSides W) := by
  refine ⟨hw.1.submatrix _,?_⟩
  intro x y
  change 0 ≤ kform (swapSides W) x y x y
  rw [kform_trans]
  exact hw.2 _ _

def mask {α : Type} [DecidableEq α] (s : Finset α) :=
  Matrix.diagonal (fun i => if i ∈ s then (1 : ℂ) else 0)

theorem mask_idem {α : Type} [DecidableEq α] [Fintype α] (s : Finset α) :
    mask s * mask s = mask s := by
  unfold mask
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  simp

theorem mask_star {α : Type} [DecidableEq α] (s : Finset α) : (mask s)ᴴ = mask s := by
  unfold mask
  rw [Matrix.diagonal_conjTranspose]
  apply congrArg diagonal
  funext i
  simp

theorem mask_product (a : Finset (Fin m)) (b : Finset (Fin n)) :
    loc (mask a) (mask b) = mask (a ×ˢ b) := by
  unfold loc mask
  rw [Matrix.diagonal_kronecker_diagonal]
  apply congrArg diagonal
  funext z
  rcases z with ⟨i,j⟩
  by_cases hi : i ∈ a <;> simp [hi]

theorem mask_trace {α : Type} [DecidableEq α] [Fintype α] (s : Finset α)
    (M : Matrix α α ℂ) : (mask s*M).trace = ∑ i ∈ s, M i i := by
  simp [mask,Matrix.trace,Matrix.diagonal_mul,ite_mul,Finset.sum_ite_mem]

theorem row_projection (a : Finset (Fin m)) : rowProjection n a = loc (mask a) (1 : Local n) := by
  apply Matrix.ext
  rintro ⟨i,r⟩ ⟨j,s⟩
  simp only [rowProjection,Matrix.sum_apply,Matrix.mul_apply, Matrix.conjTranspose_apply,
    embedBasis,rowEmbed,Pi.single_apply,loc,Matrix.kroneckerMap_apply,mask,
    Matrix.diagonal_apply,Matrix.one_apply,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte]
  by_cases hij : i = j <;> by_cases hrs : r = s <;> simp [*,eq_comm]

theorem two_side_compress {W : Mat m n} (hw : BlockPositive W)
    (a : Finset (Fin m)) (b : Finset (Fin n)) : gap (mask (a ×ˢ b)*W) ≤ gap W := by
  let P := loc (mask a) (1 : Local n)
  let Q := loc (1 : Local m) (mask b)
  have hP : Pᴴ = P := by unfold P loc; rw [Matrix.conjTranspose_kronecker,mask_star,Matrix.conjTranspose_one]
  have hP2 : P*P=P := by unfold P; rw [loc_mul,mask_idem,one_mul]
  have hp := local_bp hw (mask a) (1 : Local n)
  change BlockPositive (Pᴴ*W*P) at hp
  rw [hP] at hp
  have h1 := compression_deficit hw a
  rw [row_projection] at h1
  change gap (P*W) ≤ gap W at h1
  have h2 := compression_deficit (swap_bp hp) b
  change gap (rowProjection m b*swapSides (P*W*P)) ≤ gap (swapSides (P*W*P)) at h2
  have he : rowProjection m b = swapSides Q := by
    rw [row_projection]
    apply Matrix.ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    exact mul_comm _ _
  have hm : ∀ A B : Mat m n, swapSides A * swapSides B = swapSides (A*B) :=
    fun A B => Matrix.submatrix_mul_equiv A B _ (Equiv.prodComm _ _) _
  rw [he,hm,gap_swap,gap_swap,gap_cycle (P*W) P, ← Matrix.mul_assoc P P W,hP2] at h2
  have hqp : Q*P = mask (a ×ˢ b) := by
    unfold P Q
    rw [loc_mul, one_mul,mul_one,mask_product]
  have hpq : P*Q = mask (a ×ˢ b) := by
    unfold P Q
    rw [loc_mul, one_mul,mul_one,mask_product]
  rw [← Matrix.mul_assoc Q (P*W) P, gap_cycle (Q*(P*W)) P,
    ← Matrix.mul_assoc P Q, hpq, ← hqp, ← Matrix.mul_assoc (Q*P) P,
    Matrix.mul_assoc Q P P, hP2, hqp] at h2
  exact h2.trans h1

#print axioms two_side_compress

theorem product_projection {W E : Mat m n} (hw : Witness W) (h : nearRectangle E) :
    ∃ (A : Local m) (B : Local n), let P := loc A B
      P.IsHermitian ∧ P*P=P ∧ P.trace=4 ∧ 39/10 < (P*E).trace.re ∧ gap (P*W) ≤ deficit W := by
  obtain ⟨U,V,a,b,hcard,hnear⟩ := h
  let K := loc U.val V.val
  let S := mask (a ×ˢ b)
  have hu : K*Kᴴ=1 := by
    unfold K loc
    have h1 : U.val*U.valᴴ=1 := U.property.2
    have h2 : V.val*V.valᴴ=1 := V.property.2
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,h1,h2]
    exact Matrix.one_kronecker_one
  have hu' : Kᴴ*K=1 := by
    unfold K loc
    have h1 : U.valᴴ*U.val=1 := U.property.1
    have h2 : V.valᴴ*V.val=1 := V.property.1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,h1,h2]
    exact Matrix.one_kronecker_one
  let P := K*S*Kᴴ
  have hs : P.IsHermitian := by
    unfold P Matrix.IsHermitian
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, S,mask_star,
      Matrix.mul_assoc]
  have hp : P*P=P := by
    unfold P
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Kᴴ K,hu',one_mul, ← Matrix.mul_assoc S S, mask_idem]
  have ht : P.trace = 4 := by
    unfold P
    rw [Matrix.trace_mul_cycle, hu', Matrix.one_mul]
    unfold S mask
    rw [Matrix.trace_diagonal, Finset.sum_boole]
    rw [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_product,hcard]; norm_num
  have hpe : 39/10 < (P*E).trace.re := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm K, Matrix.mul_assoc,
      mask_trace, Complex.re_sum]
    exact hnear
  have hgap : gap (P*W) ≤ deficit W := by
    have h1 := two_side_compress (local_bp hw.1 U.val V.val) a b
    change gap (S*(Kᴴ*W*K)) ≤ gap (Kᴴ*W*K) at h1
    rw [gap_cycle (Kᴴ*W) K, ← Matrix.mul_assoc K Kᴴ W,hu,one_mul] at h1
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_assoc, gap_cycle K, Matrix.mul_assoc]
    have he : gap W = deficit W := by unfold gap deficit; rw [hw.2,Complex.one_re,one_pow]
    exact h1.trans he.le
  refine ⟨U.val*mask a*U.valᴴ,V.val*mask b*V.valᴴ,?_⟩
  dsimp only
  have he : loc (U.val*mask a*U.valᴴ) (V.val*mask b*V.valᴴ) = P := by
    rw [← loc_mul, ← loc_mul, mask_product]
    unfold P K loc S
    rw [Matrix.conjTranspose_kronecker]
  rw [he]
  exact ⟨hs,hp,ht,hpe,hgap⟩

#print axioms product_projection

abbrev DMat (m n : ℕ) := Matrix (Twice m n) (Twice m n) ℂ

def alt (W : Mat m n) : DMat m n := Matrix.of (altEntry W)

def reflectA (T : DMat m n) : DMat m n := T.submatrix swapA swapA

def omegaMat (W : Mat m n) := alt W + reflectA (alt W)

theorem alt_herm {W : Mat m n} (hw : W.IsHermitian) : (alt W).IsHermitian := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.conjTranspose_apply,alt,Matrix.of_apply,altEntry,pairEntry,Prod.swap,star_div₀,
    star_ofNat,star_sub,star_mul,hw.apply]
  ring

theorem omega_herm {W : Mat m n} (hw : W.IsHermitian) : (omegaMat W).IsHermitian :=
  (alt_herm hw).add ((alt_herm hw).submatrix _)

set_option maxHeartbeats 600000 in
theorem alt_mul (W Z : Mat m n) : alt W * alt Z = alt (W*Z) := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  let f := fun t : Twice m n => altEntry W (i,j) t * altEntry Z t (k,l)
  let g := fun t : Twice m n => W i t.1 * Z t.1 k * (W j t.2 * Z t.2 l) -
      W i t.1 * Z t.1 l * (W j t.2 * Z t.2 k)
  have h : ∀ t, 4*f t = g t + g t.swap := by
    rintro ⟨a,b⟩
    simp only [f,g,altEntry,pairEntry,Prod.swap]
    ring
  have h0 := Finset.sum_congr (s₁ := Finset.univ) rfl fun t _ => h t
  have hp : ∑ t : Twice m n, g t.swap = ∑ t, g t := Equiv.sum_comp (Equiv.prodComm _ _) g
  rw [← Finset.mul_sum, Finset.sum_add_distrib,hp] at h0
  have hg : (∑ t, g t) = 2*altEntry (W*Z) (i,j) (k,l) := by
    simp only [g,Fintype.sum_prod_type,Finset.sum_sub_distrib,← Finset.mul_sum,
      ← Finset.sum_mul,altEntry,pairEntry,Prod.swap,Matrix.mul_apply]
    ring
  rw [hg] at h0
  change (∑ t, f t) = altEntry (W*Z) (i,j) (k,l)
  linear_combination h0/4

theorem alt_trace (W : Mat m n) : 2*(alt W).trace = W.trace^2-(W*W).trace := by
  change 2*(∑ i, altEntry W i i) = (∑ i, W i i)^2 - ∑ i, (W*W) i i
  rw [Fintype.sum_prod_type]
  simp only [altEntry,pairEntry,Prod.swap,Matrix.mul_apply,Finset.sum_sub_distrib,
    ← Finset.sum_div,← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem reflect_trace (A B : DMat m n) : (A * reflectA B).trace = (reflectA A * B).trace := by
  let e : Twice m n ≃ Twice m n := ⟨swapA,swapA,fun _ => rfl,fun _ => rfl⟩
  unfold Matrix.trace
  apply Fintype.sum_equiv e
  intro i
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  exact Fintype.sum_equiv e _ _ fun j => rfl

theorem reflect_loc (A : Local m) (B : Local n) : reflectA (alt (loc A B)) = alt (loc A B) := by
  apply Matrix.ext
  rintro ⟨⟨i,a⟩,⟨k,c⟩⟩ ⟨⟨j,b⟩,⟨l,d⟩⟩
  simp only [reflectA, Matrix.submatrix_apply, swapA,alt,Matrix.of_apply,altEntry,pairEntry,
    loc, Matrix.kroneckerMap_apply,Prod.swap]
  ring

theorem wedge_return_trace (E : Mat m n) : wedgeReturn E = (alt E * reflectA (alt E)).trace := by
  unfold wedgeReturn
  rw [Fintype.sum_prod_type]
  rfl

theorem real_tr_prod {A B : Matrix ι ι ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A*B).trace.im = 0 := by
  have h : star (A*B).trace = (A*B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,ha.eq,hb.eq,Matrix.trace_mul_comm]
  have he := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at he
  linarith

theorem alt_overlap {E P : Mat m n} (he : E.IsHermitian) (hp : P.IsHermitian) :
    2*(alt P*alt E).trace.re = gap (P*E) := by
  have hh := congrArg Complex.re (alt_trace (P*E))
  rw [← alt_mul] at hh
  norm_num [Complex.mul_re, sq, real_tr_prod hp he] at hh
  unfold gap
  linarith

theorem rank_four_alt {E : Mat m n} (hp : E*E = E) (ht : E.trace = 4) :
    (alt E * alt E).trace.re = 6 := by
  have h := alt_trace E
  rw [hp,ht] at h
  rw [alt_mul,hp]
  have he : (alt E).trace = 6 := by linear_combination h/2
  rw [he]; norm_num

theorem omega_compress {W : Mat m n} (hw : Witness W) (A : Local m) (B : Local n)
    (hp : (loc A B).IsHermitian) :
    (alt (loc A B) * omegaMat W).trace.re = gap (loc A B * W) := by
  rw [omegaMat,mul_add,Matrix.trace_add,reflect_trace,reflect_loc,Complex.add_re,← two_mul]
  exact alt_overlap hw.1.1 hp

#print axioms alt_mul
#print axioms omega_compress

theorem herm_square_nonneg {A : Matrix ι ι ℂ} (ha : A.IsHermitian) : 0 ≤ (A*A).trace.re := by
  have h := Matrix.posSemidef_conjTranspose_mul_self A
  rw [ha.eq] at h
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

theorem hs_quad {A B : Matrix ι ι ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) (r : ℝ) :
    (A*A).trace.re - 2*r*(A*B).trace.re + r^2*(B*B).trace.re ≥ 0 := by
  have hr : IsSelfAdjoint (r : ℂ) := by simp [IsSelfAdjoint]
  have h := herm_square_nonneg (ha.sub (hb.smul hr))
  rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_mul_comm B A] at h
  simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h
  linarith

theorem hs_bound {A B : Matrix ι ι ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {c : ℝ} (hc : 0 < c) (h : (B*B).trace.re ≤ c) :
    (A*B).trace.re^2 ≤ (A*A).trace.re * c := by
  let u := (A*B).trace.re
  have ht := hs_quad ha hb (u/c)
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (u/c))
  change (A*A).trace.re - 2*(u/c)*u + (u/c)^2*(B*B).trace.re ≥ 0 at ht
  have he : (u/c)*c=u := div_mul_cancel₀ u hc.ne'
  have hu : u^2 = 2*(u/c)*u*c - (u/c)^2*c*c := by
    linear_combination -(2*u - (u/c)*c-u)*he
  change u^2 ≤ _
  rw [hu]
  linarith [mul_le_mul_of_nonneg_right hh hc.le, mul_nonneg ht hc.le]

theorem proj_overlap {E P : Mat m n} (he : E.IsHermitian) (hp : P.IsHermitian)
    (he2 : E*E = E) (hp2 : P*P=P) (ht : E.trace=4) (ht' : P.trace=4)
    (hpe : 39/10 < (P*E).trace.re) :
    57/10 < (alt P * alt E).trace.re ∧ (alt P * alt E).trace.re ≤ 6 := by
  have h1 := Matrix.posSemidef_conjTranspose_mul_self (1-P)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hp.eq,sub_mul,one_mul,
    mul_sub,mul_one,hp2,sub_self,sub_zero] at h1
  have h2 := h1.conjTranspose_mul_mul_same E
  rw [he.eq] at h2
  have hs := bp_hs (show BlockPositive (E*(1-P)*E) from ⟨h2.1,fun _ _ => h2.dotProduct_mulVec_nonneg _⟩)
  have hg : gap ((1-P)*E) = gap (E*(1-P)*E) := by
    rw [gap_cycle (E*(1-P)) E,← Matrix.mul_assoc E E,he2,gap_cycle E (1-P)]
  have hz : 0 ≤ gap ((1-P)*E) := by rw [hg]; exact sub_nonneg.mpr hs
  unfold gap at hz
  have he3 : (E * (P*E)).trace = (P*E).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_cycle,he2, Matrix.trace_mul_comm]
  have he4 : (P*E*E).trace = (P*E).trace := by rw [Matrix.mul_assoc,he2]
  rw [sub_mul,one_mul,sub_mul,mul_sub,mul_sub,he2,Matrix.trace_sub,ht,
    Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,ht,he3,he4] at hz
  norm_num at hz
  have ho := alt_overlap he hp
  unfold gap at ho
  have ht1 := hs_quad (alt_herm hp) (alt_herm he) 1
  rw [rank_four_alt he2 ht,rank_four_alt hp2 ht'] at ht1
  constructor <;> linarith

#print axioms proj_overlap
#print axioms hs_bound

theorem hs_residual {F A M : Matrix ι ι ℂ} (hf : F.IsHermitian) (ha : A.IsHermitian)
    (hm : M.IsHermitian) (hf6 : (F*F).trace.re = 6) (ha6 : (A*A).trace.re = 6)
    {δ q : ℝ} (hd : 0 < δ) (hM : (M*M).trace.re ≤ 2*δ^2)
    (hq : (A*F).trace.re = 6*q) :
    ((F*M).trace.re-q*(A*M).trace.re)^2 ≤ 12*(1-q^2)*δ^2 := by
  have hr : IsSelfAdjoint (q : ℂ) := by simp [IsSelfAdjoint]
  have h := hs_bound (hf.sub (ha.smul hr)) hm (by positivity : 0 < 2*δ^2) hM
  rw [sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,
      sub_mul,mul_sub,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
      Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul,
      Matrix.trace_mul_comm F A] at h
  simp only [smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,hq,ha6,hf6] at h
  linarith

theorem compression_witness {W E : Mat m n} (hw : Witness W) (hd : 0 < deficit W)
    (he : E.IsHermitian) (he2 : E*E=E) (het : E.trace = 4) (hr : nearRectangle E)
    (hM : (omegaMat W * omegaMat W).trace.re ≤ 2*deficit W^2) :
    ∃ q a : ℝ, 19/20 < q ∧ q ≤ 1 ∧ a ≤ deficit W ∧
      ((alt E * omegaMat W).trace.re-q*a)^2 ≤ 12*(1-q^2)*deficit W^2 := by
  obtain ⟨A,B,hp,hp2,hpt,hpe,hgap⟩ := product_projection hw hr
  let P := loc A B
  let q := (alt P * alt E).trace.re/6
  obtain ⟨h0,h1⟩ := proj_overlap he hp he2 hp2 het hpt hpe
  refine ⟨q,(alt P * omegaMat W).trace.re,?_,?_,?_,?_⟩
  · unfold q P; linarith
  · unfold q P; linarith
  · rw [omega_compress hw A B hp]; exact hgap
  · exact hs_residual (alt_herm he) (alt_herm hp) (omega_herm hw.1.1)
      (rank_four_alt he2 het) (rank_four_alt hp2 hpt) hd hM (by unfold q P;ring)

theorem geometry_lift {W E : Mat m n} (hw : Witness W) (hd : 0 < deficit W)
    (he : E.IsHermitian) (he2 : E*E=E) (het : E.trace = 4)
    (hM : (omegaMat W * omegaMat W).trace.re ≤ 2*deficit W^2) :
    ∃ x T U : ℝ, 0 ≤ x ∧ T-U = 2*(wedgeReturn E).re ∧ T ≤ 4*(4-x) ∧
      T ≤ (4-x)^2+x^2 ∧ (4-x)^3/16 ≤ U ∧ 0 ≤ U ∧
      (x < 1/10 → ∃ q a : ℝ, 19/20 < q ∧ q ≤ 1 ∧ a ≤ deficit W ∧
        ((alt E * omegaMat W).trace.re-q*a)^2 ≤ 12*(1-q^2)*deficit W^2) := by
  obtain ⟨x,T,U,hx,hTU,hT,hT2,hU,hU0,hr⟩ := projector_geometry he he2 het
  exact ⟨x,T,U,hx,hTU,hT,hT2,hU,hU0,fun h => compression_witness hw hd he he2 het (hr h) hM⟩

#print axioms geometry_lift
end Lift
end RankThreeEndpoint
