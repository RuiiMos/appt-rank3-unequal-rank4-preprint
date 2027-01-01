import RankThreeEndpoint.WedgeLift

noncomputable section
open scoped ComplexOrder Kronecker
open Matrix
namespace RankThreeEndpoint
namespace Lift
variable {m n : ℕ}

theorem projector_attains {W : Mat m n} (hm : 2 ≤ m) (hn : 2 ≤ n) (hw : W.IsHermitian) :
    ∃ Q : Mat m n, RankThree Q ∧ (W*Q).trace.re = kyFan3 W hw := by
  let e : Fin (Fintype.card (Idx m n)) ≃ Idx m n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let w := fun i : Idx m n => if (e.symm i).val < 3 then (1 : ℂ) else 0
  let D := diagonal w
  have hN : 3 < Fintype.card (Idx m n) := by simp [Idx]; nlinarith
  let k : Fin (Fintype.card (Idx m n)) := ⟨3,hN⟩
  have hD : RankThree D := by
    refine ⟨?_,?_,?_⟩
    · change (diagonal w)ᴴ = _
      rw [Matrix.diagonal_conjTranspose]
      apply congrArg diagonal
      funext i
      simp [w]
    · unfold D
      rw [Matrix.diagonal_mul_diagonal]
      apply congrArg diagonal
      funext i
      simp [w]
    · unfold D
      rw [Matrix.trace_diagonal, ← Equiv.sum_comp e w]
      have h : (Finset.univ.filter fun i : Fin (Fintype.card (Idx m n)) => i.val < 3) =
          Finset.Iio k := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]; rfl
      simp only [w, Equiv.symm_apply_apply, Finset.sum_boole, h, Fin.card_Iio]
      norm_num [k]
  let U := hw.eigenvectorUnitary
  refine ⟨orbit D U, rankThree_orbit hD U, ?_⟩
  let A := Matrix.diagonal (RCLike.ofReal ∘ hw.eigenvalues : Idx m n → ℂ)
  have h1 : W * orbit D U = U.val * (A * D) * star U.val := by
    have he : W = U.val * A * star U.val := hw.spectral_theorem
    have hu : star U.val * U.val = 1 := U.property.1
    calc
      _ = (U.val * A * star U.val) * orbit D U := congrArg (fun M => M * orbit D U) he
      _ = _ := by
        unfold orbit
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U.val) U.val, hu, Matrix.one_mul]
  have hu : star U.val * U.val = 1 := U.property.1
  rw [h1, Matrix.trace_mul_cycle, hu, Matrix.one_mul]
  unfold A D kyFan3
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ← Equiv.sum_comp e,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < 3 <;> simp [w, e, IsHermitian.eigenvalues, hi]

theorem pure_not_max {W : Mat m n} (hw : Witness W) {Q : Mat m n} (hq : RankThree Q)
    (ht : (W*Q).trace.re = 3/2) (z : Idx m n → ℂ) (hz : W = vecMulVec z (star z)) : False := by
  have h : W.PosSemidef := by rw [hz]; exact Matrix.posSemidef_vecMulVec_self_star z
  have hp := Matrix.posSemidef_conjTranspose_mul_self (1-Q)
  have h1 : Qᴴ = Q := hq.1
  have h2 : Q*Q = Q := hq.2.1
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h1, sub_mul, one_mul,
      mul_sub, mul_one, h2, sub_self, sub_zero] at hp
  have hk := (Complex.nonneg_iff.mp (psd_trace_product h hp)).1
  rw [mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re, hw.2, Complex.one_re] at hk
  linarith

structure Schmidt (Z : Matrix (Fin m) (Fin n) ℂ) where
  A : Matrix (Fin m) (Fin n) ℂ
  B : Matrix (Fin n) (Fin n) ℂ
  s : Fin n → ℝ
  nn : ∀ i, 0 ≤ s i
  mass : ∑ i, s i ^ 2 = 1
  gram : Aᴴ * A = diagonal (fun i => if s i = 0 then (0 : ℂ) else 1)
  gramB : Bᴴ * B = 1
  decomp : Z = A * diagonal (fun i => (s i : ℂ)) * Bᴴ

theorem col_zero {X : Matrix (Fin m) (Fin n) ℂ} (i : Fin n) (h : (Xᴴ * X) i i = 0) :
    ∀ k, X k i = 0 := by
  have he := congrArg Complex.re h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] at he
  intro k
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖X i _‖)).mp he k
    (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)

theorem schmidt_exists (Z : Matrix (Fin m) (Fin n) ℂ) (ht : (Zᴴ * Z).trace = 1) :
    Nonempty (Schmidt Z) := by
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
  refine ⟨⟨A,B,s,fun i => Real.sqrt_nonneg _,?_,?_,hB,?_⟩⟩
  · simp only [hs]
    have eq := congrArg Complex.re (hG.1.trace_eq_sum_eigenvalues.symm.trans ht)
    simpa [Complex.re_sum] using eq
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
        simp [col_zero i h0 k]
      · have hi : (s i : ℂ) ≠ 0 := by exact_mod_cast h
        rw [mul_assoc, inv_mul_cancel₀ hi, mul_one]
    rw [he]
    unfold X
    rw [Matrix.mul_assoc, hB', Matrix.mul_one]

#print axioms projector_attains
#print axioms schmidt_exists

variable {Z : Matrix (Fin m) (Fin n) ℂ}

def Schmidt.K (S : Schmidt Z) := S.A ⊗ₖ S.B

theorem Schmidt.gramK (S : Schmidt Z) : S.Kᴴ * S.K =
    diagonal (fun i : Idx n n => if S.s i.1 = 0 then (0 : ℂ) else 1) := by
  unfold Schmidt.K
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, S.gram, S.gramB,
    ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  simp

theorem Schmidt.defectK (S : Schmidt Z) : (1-S.Kᴴ * S.K).PosSemidef := by
  rw [S.gramK, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  by_cases hi : S.s i.1 = 0 <;> simp [hi]

theorem Schmidt.projection (S : Schmidt Z) : S.K * S.Kᴴ * S.K = S.K := by
  rw [Matrix.mul_assoc, S.gramK]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal]
  by_cases h : S.s j.1 = 0
  · have hz : (S.Kᴴ*S.K) j j = 0 := by rw [S.gramK, Matrix.diagonal_apply_eq]; simp [h]
    have hx : ∑ i, ‖S.K i j‖ ^ 2 = 0 := by
      have he := congrArg Complex.re hz
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] using he
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖S.K i j‖)).mp hx i
      (Finset.mem_univ _)
    simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hi)]
  · simp [h]

theorem Schmidt.defectK' (S : Schmidt Z) : (1-S.K * S.Kᴴ).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1-S.K*S.Kᴴ)
  have he : S.K*S.Kᴴ*(S.K*S.Kᴴ) = S.K*S.Kᴴ := by rw [← Matrix.mul_assoc, S.projection]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, sub_mul, one_mul, mul_sub, mul_one, he,
    sub_self, sub_zero] at h
  exact h

def Schmidt.R (S : Schmidt Z) (Q : Mat m n) : Mat n n := S.Kᴴ * Q * S.K

theorem proj_bounds {Q : Mat m n} (hq : RankThree Q) : Q.PosSemidef ∧ (1-Q).PosSemidef := by
  have h1 := Matrix.posSemidef_conjTranspose_mul_self Q
  have h2 := Matrix.posSemidef_conjTranspose_mul_self (1-Q)
  have herm : Qᴴ = Q := hq.1
  have idem : Q*Q = Q := hq.2.1
  rw [herm, idem] at h1
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, herm, sub_mul, one_mul,
      mul_sub, mul_one, idem, sub_self, sub_zero] at h2
  exact ⟨h1,h2⟩

theorem Schmidt.bounds (S : Schmidt Z) {Q : Mat m n} (hq : RankThree Q) :
    (S.R Q).PosSemidef ∧ (1-S.R Q).PosSemidef ∧ (S.R Q).trace.re ≤ 3 := by
  obtain ⟨h1,h2⟩ := proj_bounds hq
  refine ⟨h1.conjTranspose_mul_mul_same S.K, ?_, ?_⟩
  · have hh := S.defectK.add (h2.conjTranspose_mul_mul_same S.K)
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, sub_add_sub_cancel] at hh
    exact hh
  · have h := (Complex.nonneg_iff.mp (psd_trace_product S.defectK' h1)).1
    rw [sub_mul, one_mul, Matrix.trace_sub, Complex.sub_re, hq.2.2] at h
    unfold Schmidt.R
    rw [Matrix.trace_mul_cycle]
    norm_num at h
    linarith

def weightedSwap (s : Fin n → ℝ) : Mat n n := fun i j =>
  if j = i.swap then (s i.1 : ℂ) * s i.2 else 0

theorem Schmidt.pt_eq (S : Schmidt Z) (z : Idx m n → ℂ) (hz : ∀ i j, Z i j = z (i,j)) :
    pt (vecMulVec z (star z)) = S.K * weightedSwap S.s * S.Kᴴ := by
  have hz' : ∀ i j, z (i,j) = ∑ k, S.A i k * S.s k * star (S.B j k) := by
    intro i j
    rw [← hz]
    refine (congrArg (fun M => M i j) S.decomp).trans ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_assoc]
  simp only [pt, Matrix.vecMulVec_apply, Pi.star_apply, hz', Matrix.mul_apply,
    weightedSwap, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.conjTranspose_apply, Schmidt.K, Matrix.kroneckerMap_apply, star_sum, star_mul,
    Complex.star_def, Complex.conj_ofReal, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp [Prod.swap]
  ring

theorem Schmidt.trace_formula (S : Schmidt Z) (Q : Mat m n) :
    ((S.K * weightedSwap S.s * S.Kᴴ) * Q).trace.re =
      ∑ i : Idx n n, S.s i.1 * S.s i.2 * (S.R Q i.swap i).re := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm (S.K * weightedSwap S.s)]
  have e : (S.Kᴴ * Q * (S.K * weightedSwap S.s)).trace =
      (weightedSwap S.s * S.R Q).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rfl
  rw [e]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, weightedSwap, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, mul_zero, add_zero]

#print axioms Schmidt.bounds
#print axioms Schmidt.pt_eq
#print axioms Schmidt.trace_formula

theorem psd_re_off {ι : Type} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℂ}
    (hr : R.PosSemidef) (i j : ι) :
    (R i j).re ≤ ((R i i).re + (R j j).re)/2 ∧
    - (R i j).re ≤ ((R i i).re + (R j j).re)/2 := by
  have hr' : (R j i).re = (R i j).re := by
    have h := congrArg Complex.re (hr.1.apply i j)
    simpa using h
  have h1 := (Complex.nonneg_iff.mp
    (hr.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1))).1
  have h2 := (Complex.nonneg_iff.mp
    (hr.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1))).1
  simp [Matrix.mulVec_sub, Matrix.mulVec_add, sub_dotProduct, add_dotProduct,
    dotProduct_add, dotProduct_sub, hr'] at h1 h2
  constructor <;> linarith

theorem effect_re_off {ι : Type} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℂ}
    (hr : R.PosSemidef) (hu : (1-R).PosSemidef) {i j : ι} (h : i ≠ j) : (R i j).re ≤ 1/2 := by
  have ha := (psd_re_off hr i j).1
  have hb := (psd_re_off hu i j).2
  simp [h] at hb
  linarith

theorem two_largest (hn : 2 ≤ n) (s : Fin n → ℝ) :
    ∃ i j, i ≠ j ∧ (∀ k, s k ≤ s i) ∧ (∀ k, k ≠ i → s k ≤ s j) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ s ⟨a,Finset.mem_univ _⟩
  have hne : (Finset.univ.erase i).Nonempty := by
    by_cases h : a = i
    · exact ⟨b, Finset.mem_erase.mpr ⟨h ▸ hab.symm,Finset.mem_univ _⟩⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩
  obtain ⟨j,hj,hj'⟩ := Finset.exists_max_image _ s hne
  exact ⟨i,j,(Finset.mem_erase.mp hj).1.symm,fun k => hi k (Finset.mem_univ _),
    fun k h => hj' k (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)⟩

theorem mass_pair {s : Fin n → ℝ} (hm : ∑ k, s k ^ 2 = 1) {i j : Fin n} (hij : i ≠ j) :
    s i ^ 2 + s j ^ 2 ≤ 1 ∧ ∀ k, k ≠ i → k ≠ j → s k ^ 2 ≤ 1-s i ^ 2-s j ^ 2 := by
  have h : ∑ k ∈ (Finset.univ.erase i).erase j, s k ^ 2 = 1 - s i ^ 2 - s j ^ 2 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩),
      Finset.sum_erase_eq_sub (Finset.mem_univ _), hm]
  have hn : 0 ≤ 1 - s i ^ 2 - s j ^ 2 := by rw [← h]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith, ?_⟩
  intro k hki hkj
  rw [← h]
  exact Finset.single_le_sum (f := fun k => s k ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩⟩)

def cutoff (a b : ℝ) := max (b^2) (a * min b (Real.sqrt (1-a^2-b^2)))

theorem cutoff_rigid {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^2 + b^2 ≤ 1)
    (hh : 3/2 ≤ a^2+a*b+cutoff a b) : a^2 = 1/2 ∧ b^2 = 1/2 ∧ a = b := by
  unfold cutoff at hh
  rcases max_choice (b^2) (a * min b (Real.sqrt (1-a^2-b^2))) with he|he
  · rw [he] at hh
    have heq : a = b := by nlinarith [sq_nonneg (a-b)]
    subst b
    exact ⟨by linarith,by linarith,rfl⟩
  · rw [he] at hh
    have h0 := Real.sq_sqrt (by linarith : 0 ≤ 1-a^2-b^2)
    have h1 := mul_le_mul_of_nonneg_left (min_le_right b (Real.sqrt (1-a^2-b^2))) ha
    have h2 := sq_nonneg (a/2-b)
    have h3 := sq_nonneg (a/2-Real.sqrt (1-a^2-b^2))
    have hf : a^2 = 1 := by nlinarith [sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg b]
    have h4 := mul_le_mul_of_nonneg_left (min_le_left b (Real.sqrt (1-a^2-b^2))) ha
    have h5 : a*b = 0 := by rw [hb0, mul_zero]
    exfalso
    linarith only [h4, h5, hf, hh]

theorem cutoff_point {s : Fin n → ℝ} (hn : ∀ k, 0 ≤ s k) (hm : ∑ k, s k ^ 2 = 1)
    {i j : Fin n} (hij : i ≠ j) (hi : ∀ k, s k ≤ s i) (hj : ∀ k, k ≠ i → s k ≤ s j)
    (k l : Fin n) (h1 : (k,l) ≠ (i,i)) (h2 : (k,l) ≠ (i,j)) (h3 : (k,l) ≠ (j,i)) :
    s k * s l ≤ cutoff (s i) (s j) := by
  have hb : ∀ t, t ≠ i → t ≠ j → s t ≤ min (s j) (Real.sqrt (1-s i^2-s j^2)) := by
    intro t hki hkj
    exact le_min (hj _ hki) (Real.le_sqrt_of_sq_le ((mass_pair hm hij).2 t hki hkj))
  by_cases hk : k = i
  · subst k
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (hb _ (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))) (hn i))
  by_cases hl : l = i
  · subst l
    rw [mul_comm]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (hb _ hk (fun h => h3 (by rw [h]))) (hn i))
  · exact le_max_of_le_left (by rw [sq]; exact mul_le_mul (hj k hk) (hj l hl) (hn l) (hn j))

#print axioms cutoff_rigid

theorem spt_sum_bound {s : Fin n → ℝ} (hn : ∀ k, 0 ≤ s k) (hm : ∑ k, s k ^ 2 = 1)
    {i j : Fin n} (hij : i ≠ j) (hi : ∀ k, s k ≤ s i) (hj : ∀ k, k ≠ i → s k ≤ s j)
    {R : Mat n n} (hr : R.PosSemidef) (hu : (1-R).PosSemidef) (ht : R.trace.re ≤ 3) :
    ∑ k : Idx n n, s k.1 * s k.2 * (R k.swap k).re ≤ s i^2 + s i*s j + cutoff (s i) (s j) := by
  let t := cutoff (s i) (s j)
  have ht0 : 0 ≤ t := le_max_of_le_left (sq_nonneg _)
  have ht1 : t ≤ s i*s j := max_le (by nlinarith [hi j, hn j])
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (hn i))
  have ht2 : t ≤ s i^2 := ht1.trans (by nlinarith [hi j, hn i])
  let D := fun k : Idx n n => ((R k.swap k.swap).re + (R k k).re)/2
  have hD : ∑ k, D k ≤ 3 := by
    have hs : ∑ k : Idx n n, (R k.swap k.swap).re = ∑ k, (R k k).re :=
      Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) fun k => (R k k).re
    change (∑ k, R k k).re ≤ 3 at ht
    rw [Complex.re_sum] at ht
    unfold D
    rw [← Finset.sum_div, Finset.sum_add_distrib, hs]
    linarith
  let u := (s i*s j-t)/2
  have cross : ∀ k : Idx n n, k.swap ≠ k →
      s i * s j * (R k.swap k).re ≤ t * D k + u := by
    intro k hk
    have hx : (R k.swap k).re ≤ D k := (psd_re_off hr k.swap k).1
    have hy := effect_re_off hr hu hk
    unfold u
    linarith [mul_le_mul_of_nonneg_left hx ht0,
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht1)]
  have hpoint : ∀ k : Idx n n, s k.1 * s k.2 * (R k.swap k).re ≤
      t * D k + (if k = (i,i) then s i^2-t else 0) +
      (if k = (i,j) then u else 0) + (if k = (j,i) then u else 0) := by
    rintro ⟨k,l⟩
    by_cases h1 : (k,l) = (i,i)
    · obtain ⟨hk,hl⟩ := Prod.mk.inj h1
      subst k; subst l
      have h := (Complex.nonneg_iff.mp (hu.diag_nonneg (i := (i,i)))).1
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h
      simp [hij, D]
      linarith [mul_nonneg (sub_nonneg.mpr ht2) h]
    rw [ite_eq_right h1, add_zero]
    by_cases h2 : (k,l) = (i,j)
    · obtain ⟨hk,hl⟩ := Prod.mk.inj h2
      subst k; subst l
      simpa [hij, hij.symm] using cross (i,j) (by simp [hij.symm])
    rw [ite_eq_right h2, add_zero]
    by_cases h3 : (k,l) = (j,i)
    · obtain ⟨hk,hl⟩ := Prod.mk.inj h3
      subst k; subst l
      simpa [mul_comm (s j) (s i)] using cross (j,i) (by simp [hij])
    rw [ite_eq_right h3, add_zero]
    have hd : 0 ≤ D (k,l) := div_nonneg (add_nonneg
      (Complex.nonneg_iff.mp hr.diag_nonneg).1 (Complex.nonneg_iff.mp hr.diag_nonneg).1)
      (by norm_num)
    exact (mul_le_mul_of_nonneg_left (psd_re_off hr _ _).1 (mul_nonneg (hn k) (hn l))).trans
      (mul_le_mul_of_nonneg_right (cutoff_point hn hm hij hi hj k l h1 h2 h3) hd)
  have H := Finset.sum_le_sum (s := Finset.univ) fun k _ => hpoint k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at H
  unfold u at H
  change _ ≤ s i ^ 2 + s i*s j + t
  linarith [mul_le_mul_of_nonneg_left hD ht0]

#print axioms spt_sum_bound

def takeTwo (i j : Fin n) : Fin 2 → Fin n := fun k => if k = 0 then i else j

theorem takeTwo_inj {i j : Fin n} (h : i ≠ j) : Function.Injective (takeTwo i j) := by
  intro k l he
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;>
    simp [takeTwo, hk,hl,h,h.symm] at he <;> omega

theorem two_columns {i j : Fin n} (h : i ≠ j) (X : Matrix (Fin m) (Fin n) ℂ)
    (d : Fin n → ℂ) (hd : Xᴴ*X = diagonal d) (hi : d i = 1) (hj : d j = 1) :
    (X.submatrix id (takeTwo i j))ᴴ * X.submatrix id (takeTwo i j) = 1 := by
  apply Matrix.ext
  intro k l
  change (Xᴴ*X) (takeTwo i j k) (takeTwo i j l) = _
  simp only [hd, Matrix.diagonal_apply, Matrix.one_apply, (takeTwo_inj h).eq_iff]
  by_cases hk : k = 0 <;> simp [takeTwo,hk,hi,hj]

theorem Schmidt.two_terms (S : Schmidt Z) {i j : Fin n} (hij : i ≠ j)
    (hi : S.s i^2 = 1/2) (hj : S.s j^2 = 1/2) (h : S.s i = S.s j)
    (a : Fin m) (b : Fin n) :
    Z a b = ((S.s i : ℂ) * (S.A a i * star (S.B b i) + S.A a j * star (S.B b j))) := by
  let f := fun k => S.A a k * (S.s k : ℂ) * star (S.B b k)
  have hsub : ∑ k ∈ ({i,j} : Finset _), f k = ∑ k, f k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have ht := (mass_pair S.mass hij).2 k hk.1 hk.2
    have hz : S.s k = 0 := by nlinarith
    simp [f,hz]
  have he : Z a b = ∑ k, f k := by
    refine (congrArg (fun M => M a b) S.decomp).trans ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, f]
  rw [he, ← hsub, Finset.sum_pair hij]
  unfold f
  rw [h]
  ring

theorem Schmidt.bell (S : Schmidt Z) {i j : Fin n} (hij : i ≠ j)
    (hi : S.s i^2 = 1/2) (hj : S.s j^2 = 1/2) (h : S.s i = S.s j)
    {W : Mat m n} (he : ∀ a b, W a b = Z a.1 b.2 * star (Z b.1 a.2)) : IsBellPT W := by
  have hi' : S.s i ≠ 0 := by intro hx; rw [hx] at hi; norm_num at hi
  have hj' : S.s j ≠ 0 := by rwa [← h]
  have hb : S.Bᴴ * S.B = diagonal (fun _ => 1) := by rw [S.gramB, Matrix.diagonal_one]
  refine ⟨S.A.submatrix id (takeTwo i j), S.B.submatrix id (takeTwo i j),
    two_columns hij S.A _ S.gram (by simp [hi']) (by simp [hj']),
    two_columns hij S.B _ hb rfl rfl, ?_⟩
  intro a b
  rw [he, S.two_terms hij hi hj h, S.two_terms hij hi hj h]
  have hiC : (S.s i : ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow, hi]; norm_num
  simp only [Fin.sum_univ_two, Matrix.submatrix_apply, id_eq, takeTwo, ↓reduceIte,
    star_mul, star_add, Complex.star_def, Complex.conj_ofReal]
  simp
  simp only [← Complex.star_def]
  linear_combination (S.A a.1 i * star (S.B b.2 i) + S.A a.1 j * star (S.B b.2 j)) *
    (S.B a.2 i * star (S.A b.1 i) + S.B a.2 j * star (S.A b.1 j)) * hiC

theorem pure_pt_rigid {W : Mat m n} (hn : 2 ≤ n) (hw : Witness W)
    {Q : Mat m n} (hq : RankThree Q) (ht : (W*Q).trace.re = 3/2)
    (z : Idx m n → ℂ) (hz : pt W = vecMulVec z (star z)) : IsBellPT W := by
  let Z : Matrix (Fin m) (Fin n) ℂ := fun i j => z (i,j)
  have hZ : (Zᴴ * Z).trace = 1 := by
    have h := (pt_witness hw).2
    rw [hz, Matrix.trace_vecMulVec, dotProduct_comm] at h
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simpa only [
      dotProduct, Fintype.sum_prod_type, Pi.star_apply, Z, mul_comm] using h
  obtain ⟨S⟩ := schmidt_exists Z hZ
  obtain ⟨i,j,hij,hi,hj⟩ := two_largest hn S.s
  have hEq : W = S.K * weightedSwap S.s * S.Kᴴ := by
    have h := S.pt_eq z (fun _ _ => rfl)
    rw [← hz] at h
    exact h
  obtain ⟨h1,h2,h3⟩ := S.bounds hq
  have hh := spt_sum_bound S.nn S.mass hij hi hj h1 h2 h3
  rw [hEq, S.trace_formula] at ht
  rw [ht] at hh
  obtain ⟨ha,hb,he⟩ := cutoff_rigid (S.nn i) (S.nn j) (mass_pair S.mass hij).1 hh
  apply S.bell hij ha hb he
  intro a b
  exact congrArg (fun M => M (a.1,b.2) (b.1,a.2)) hz

end Lift

theorem bell_rigidity {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {W : Mat m n} (hw : Witness W)
    (h32 : kyFan3 W hw.1.1 = 3/2) (hd0 : deficit W = 0) : IsBellPT W := by
  obtain ⟨Q,hq,ht⟩ := Lift.projector_attains hm hn hw.1.1
  rw [h32] at ht
  rcases Lift.zero_deficit_classification hw hd0 with ⟨z,hz⟩|⟨z,hz⟩
  · exact (Lift.pure_not_max hw hq ht z hz).elim
  · exact Lift.pure_pt_rigid hn hw hq ht z hz

#print axioms bell_rigidity

namespace Lift

theorem pure_pt_bound {m n : ℕ} {W : Mat m n} (hn : 2 ≤ n) (hw : Witness W)
    {Q : Mat m n} (hq : RankThree Q) (z : Idx m n → ℂ)
    (hz : pt W = vecMulVec z (star z)) : (W*Q).trace.re ≤ 3/2 := by
  let Z : Matrix (Fin m) (Fin n) ℂ := fun i j => z (i,j)
  have hZ : (Zᴴ * Z).trace = 1 := by
    have h := (pt_witness hw).2
    rw [hz, Matrix.trace_vecMulVec, dotProduct_comm] at h
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simpa only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, Z, mul_comm] using h
  obtain ⟨S⟩ := schmidt_exists Z hZ
  obtain ⟨i,j,hij,hi,hj⟩ := two_largest hn S.s
  have hEq : W = S.K * weightedSwap S.s * S.Kᴴ := by
    have h := S.pt_eq z (fun _ _ => rfl)
    rw [← hz] at h
    exact h
  obtain ⟨h1,h2,h3⟩ := S.bounds hq
  have hh := spt_sum_bound S.nn S.mass hij hi hj h1 h2 h3
  rw [hEq, S.trace_formula]
  apply hh.trans
  by_contra! hlarge
  obtain ⟨ha,hb,he⟩ := cutoff_rigid (S.nn i) (S.nn j) (mass_pair S.mass hij).1 hlarge.le
  have hu : cutoff (S.s i) (S.s j) ≤ S.s i * S.s j :=
    max_le (by rw [he,sq]) (mul_le_mul_of_nonneg_left (min_le_left _ _) (S.nn i))
  rw [he] at hlarge hu
  nlinarith

end Lift

theorem zero_deficit_kyFan {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {W : Mat m n}
    (hw : Witness W) (hd0 : deficit W = 0) : kyFan3 W hw.1.1 ≤ 3/2 := by
  obtain ⟨Q,hq,ht⟩ := Lift.projector_attains hm hn hw.1.1
  rw [← ht]
  rcases Lift.zero_deficit_classification hw hd0 with ⟨z,hz⟩|⟨z,hz⟩
  · have h : W.PosSemidef := by rw [hz]; exact Matrix.posSemidef_vecMulVec_self_star z
    have hp := (Lift.proj_bounds hq).2
    have hk := (Complex.nonneg_iff.mp (psd_trace_product h hp)).1
    rw [mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re, hw.2, Complex.one_re] at hk
    linarith
  · exact Lift.pure_pt_bound hn hw hq z hz

#print axioms zero_deficit_kyFan
end RankThreeEndpoint
