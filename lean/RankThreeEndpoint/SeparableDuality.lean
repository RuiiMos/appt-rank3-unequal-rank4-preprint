import RankThreeEndpoint.Defs
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section
open scoped ComplexOrder Matrix.Norms.Elementwise Kronecker
open Matrix
namespace RankThreeEndpoint

variable {m n : ℕ}

private def weights (r : ℕ) : Set (Fin r → ℝ) :=
  {w | ∀ i, 0 ≤ w i} ∩ {w | ∑ i, w i = 1}

private theorem compact_weights (r : ℕ) : IsCompact (weights r) := by
  have hclosed : IsClosed (weights r) := by
    apply IsClosed.inter
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (by fun_prop) continuous_const
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin r → ℝ)) (b := 1)) hclosed
  intro w hw
  refine ⟨hw.1, fun i => ?_⟩
  change w i ≤ 1
  rw [← hw.2]
  exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

-- Carathéodory bounds the necessary lengths, even in the full real matrix space.
private theorem compact_hull {K : Set (Mat m n)} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  classical
  let N := Module.finrank ℝ (Mat m n) + 1
  let S (r : ℕ) := (weights r) ×ˢ (Set.univ.pi (fun _ : Fin r => K))
  let g (r : ℕ) (u : (Fin r → ℝ) × (Fin r → Mat m n)) := ∑ i, u.1 i • u.2 i
  have he : convexHull ℝ K = ⋃ r ∈ Set.Iic N, g r '' S r := by
    ext X
    constructor
    · intro hx
      obtain ⟨ι, fi, Z, w, hZ, ha, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      have hc : Fintype.card ι ≤ N := ha.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      refine Set.mem_iUnion₂.mpr ⟨Fintype.card ι, hc, (w ∘ e, Z ∘ e), ?_, ?_⟩
      · exact ⟨⟨fun i => (hw (e i)).le, (e.sum_comp w).trans hw1⟩,
          fun i _ => hZ ⟨e i, rfl⟩⟩
      · exact (e.sum_comp (fun j => w j • Z j)).trans hsum
    · intro hx
      obtain ⟨r, _, ⟨w,Z⟩, ⟨hw,hZ⟩, he⟩ := Set.mem_iUnion₂.mp hx
      exact mem_convexHull_of_exists_fintype w Z hw.1 hw.2 (fun i => hZ i trivial) he
  rw [he]
  apply (Set.finite_Iic N).isCompact_biUnion
  intro r _
  have hc : IsCompact (S r) := (compact_weights r).prod
    (isCompact_univ_pi (fun _ => hK))
  exact hc.image (by unfold g; fun_prop)

private abbrev Vec (m : ℕ) := EuclideanSpace ℂ (Fin m)

private def localRay (x : Vec m) : Local m := vecMulVec x.ofLp (star x.ofLp)

private def ray (x : Vec m) (y : Vec n) : Mat m n :=
  vecMulVec (prodVec x.ofLp y.ofLp) (star (prodVec x.ofLp y.ofLp))

private theorem ray_eq (x : Vec m) (y : Vec n) : ray x y = localRay x ⊗ₖ localRay y := by
  ext i j
  simp only [ray, localRay, kroneckerMap_apply, vecMulVec_apply, Pi.star_apply, prodVec, star_mul]
  ring

private theorem localRay_density {x : Vec m} (hx : ‖x‖ = 1) : Density (localRay x) := by
  refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
  rw [localRay, trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, hx]
  simp

private def pureSet (m n : ℕ) : Set (Mat m n) :=
  (fun u : Vec m × Vec n => ray u.1 u.2) ''
    (Metric.sphere 0 1 ×ˢ Metric.sphere 0 1)

private theorem compact_pure : IsCompact (pureSet m n) := by
  apply ((isCompact_sphere (0 : Vec m) 1).prod (isCompact_sphere (0 : Vec n) 1)).image
  apply continuous_matrix
  intro i j
  simp only [ray, vecMulVec_apply, prodVec, Pi.star_apply]
  fun_prop

private theorem ray_info {x : Vec m} {y : Vec n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (ray x y).IsHermitian ∧ (ray x y).trace = 1 := by
  refine ⟨(posSemidef_vecMulVec_self_star _).isHermitian, ?_⟩
  rw [ray_eq, trace_kronecker, (localRay_density hx).2, (localRay_density hy).2, one_mul]

private theorem hull_separable {X : Mat m n} (hx : X ∈ convexHull ℝ (pureSet m n)) :
    Separable X := by
  classical
  obtain ⟨ι, fi, w, Z, hw, hw1, hZ, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have h : ∀ i, ∃ a : Local m, ∃ b : Local n, Density a ∧ Density b ∧ Z i = a ⊗ₖ b := by
    intro i
    obtain ⟨⟨x,y⟩, ⟨hx,hy⟩, he⟩ := hZ i
    refine ⟨localRay x, localRay y, localRay_density ?_, localRay_density ?_,
      he.symm.trans (ray_eq x y)⟩
    · simpa using hx
    · simpa using hy
  choose a b hab using h
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, w ∘ e, a ∘ e, b ∘ e, fun i => ⟨hw _, (hab _).1, (hab _).2.1⟩,
    (e.sum_comp w).trans hw1, ?_⟩
  intro i j
  rw [← hsum, ← e.sum_comp (fun k => w k • Z k)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Function.comp_apply,
    fun k => (hab k).2.2, kroneckerMap_apply]

-- A complex linear functional is a trace pairing with its transposed coefficients.
private theorem functional_trace (f : StrongDual ℂ (Mat m n)) :
    ∃ A : Mat m n, ∀ Y, (A * Y).trace = f Y := by
  refine ⟨fun i j => f (Matrix.single j i 1), ?_⟩
  intro Y
  conv_rhs => rw [matrix_eq_sum_single Y]
  simp only [Matrix.trace, diag_apply, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

private theorem shifted_trace (f : StrongDual ℂ (Mat m n)) (c : ℝ) :
    ∃ H : Mat m n, H.IsHermitian ∧ ∀ Y : Mat m n, Y.IsHermitian → Y.trace = 1 →
      (H * Y).trace.re = 2 * ((f Y).re - c) := by
  obtain ⟨A,hA⟩ := functional_trace f
  refine ⟨A + Aᴴ - ((2*c : ℝ) : ℂ) • 1, ?_, ?_⟩
  · apply IsHermitian.sub
    · show (A + Aᴴ)ᴴ = A + Aᴴ
      rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    · exact isHermitian_one.smul (by simp [isSelfAdjoint_iff])
  intro Y hY hTr
  have he : (Aᴴ * Y).trace = star (f Y) := by
    rw [← hA, ← trace_conjTranspose, conjTranspose_mul, hY.eq, trace_mul_comm]
  rw [sub_mul, add_mul, Matrix.smul_mul, one_mul, trace_sub, trace_add, trace_smul,
    hTr, he, hA, smul_eq_mul, mul_one]
  simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re]
  ring

private theorem trace_real {H Y : Mat m n} (hH : H.IsHermitian) (hY : Y.IsHermitian) :
    (H * Y).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (H * Y).trace = _
  rw [← trace_conjTranspose, conjTranspose_mul, hY.eq, hH.eq, trace_mul_comm]

private theorem ray_smul (x : Vec m) (y : Vec n) (r s : ℝ) :
    ray (r • x) (s • y) = (r^2 * s^2 : ℝ) • ray x y := by
  ext i j
  simp only [ray, vecMulVec_apply, prodVec, Pi.star_apply, PiLp.smul_apply,
    Matrix.smul_apply, Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_mul, Complex.ofReal_pow]
  ring

private theorem ray_nonneg {H : Mat m n}
    (hp : ∀ x : Vec m, ∀ y : Vec n, ‖x‖ = 1 → ‖y‖ = 1 → 0 < (H * ray x y).trace.re)
    (x : Vec m) (y : Vec n) : 0 ≤ (H * ray x y).trace.re := by
  by_cases hx : x = 0
  · have hz : ray x y = 0 := by ext i j; simp [hx, ray, vecMulVec_apply, prodVec]
    rw [hz, mul_zero, trace_zero]; exact le_rfl
  by_cases hy : y = 0
  · have hz : ray x y = 0 := by ext i j; simp [hy, ray, vecMulVec_apply, prodVec]
    rw [hz, mul_zero, trace_zero]; exact le_rfl
  let u := ‖x‖⁻¹ • x
  let v := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hx]
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, norm_ne_zero_iff.mpr hy]
  have h : ray x y = (‖x‖^2 * ‖y‖^2) • ray u v := by
    rw [← ray_smul]
    simp [u, v, smul_smul, norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hy]
  rw [h, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (by positivity) (hp u v hu hv).le

private theorem trace_pos {H : Mat m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hp : ∀ x : Vec m, ∀ y : Vec n, ‖x‖ = 1 → ‖y‖ = 1 → 0 < (H * ray x y).trace.re) :
    0 < H.trace.re := by
  have hd : ∀ i : Idx m n, 0 < (H i i).re := by
    rintro ⟨i,j⟩
    let x : Vec m := EuclideanSpace.single i 1
    let y : Vec n := EuclideanSpace.single j 1
    have h := hp x y (by simp [x, EuclideanSpace.single]) (by simp [y, EuclideanSpace.single])
    have he : prodVec x.ofLp y.ofLp = Pi.single (i,j) 1 := by
      ext ⟨k,l⟩
      simp [prodVec, x, y, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply,
        Prod.mk.injEq, ite_and]
      split_ifs <;> rfl
    rw [ray, he, mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
      Pi.star_single, star_one, single_dotProduct, one_mul, mulVec_single_one] at h
    exact h
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_pos (fun i _ => hd i)
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩

private theorem normalize_witness {H : Mat m n} (hH : H.IsHermitian)
    (htr : 0 < H.trace.re)
    (hp : ∀ x : Vec m, ∀ y : Vec n, ‖x‖ = 1 → ‖y‖ = 1 → 0 < (H * ray x y).trace.re) :
    Witness ((H.trace.re⁻¹ : ℝ) • H) := by
  refine ⟨⟨hH.smul (by simp [isSelfAdjoint_iff]), ?_⟩, ?_⟩
  · intro x y
    let u : Vec m := WithLp.toLp 2 x
    let v : Vec n := WithLp.toLp 2 y
    have hreal := trace_real hH (posSemidef_vecMulVec_self_star (prodVec x y)).isHermitian
    have h0 := ray_nonneg hp u v
    have h : 0 ≤ (((H.trace.re⁻¹ : ℝ) • H) * ray u v).trace := by
      rw [Matrix.smul_mul, trace_smul, Complex.real_smul]
      exact mul_nonneg (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr htr.le, rfl⟩)
        (Complex.nonneg_iff.mpr ⟨h0, hreal.symm⟩)
    rw [ray, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at h
    exact h
  · have hi : H.trace.im = 0 := by simpa using trace_real hH isHermitian_one
    have he : H.trace = (H.trace.re : ℂ) := by apply Complex.ext <;> simp [hi]
    rw [trace_smul, Complex.real_smul, Complex.ofReal_inv, he]
    exact inv_mul_cancel₀ (by exact_mod_cast htr.ne')

theorem separable_of_witness_nonneg {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {X : Mat m n}
    (hH : X.IsHermitian) (hTr : X.trace = 1)
    (hW : ∀ W : Mat m n, Witness W → 0 ≤ (W * X).trace.re) : Separable X := by
  apply hull_separable
  by_contra hx
  let _ : LocallyConvexSpace ℝ (Mat m n) := NormedSpace.toLocallyConvexSpace
  obtain ⟨f,c,hx,hc⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ)
    (convex_convexHull ℝ (pureSet m n)) (compact_hull compact_pure).isClosed hx
  obtain ⟨H,hH',he⟩ := shifted_trace f c
  have hp : ∀ x : Vec m, ∀ y : Vec n, ‖x‖ = 1 → ‖y‖ = 1 → 0 < (H * ray x y).trace.re := by
    intro x y h1 h2
    obtain ⟨hh,ht⟩ := ray_info h1 h2
    rw [he _ hh ht]
    have h : c < (f (ray x y)).re := hc _ (subset_convexHull ℝ (pureSet m n)
      ⟨(x,y), ⟨by simpa using h1, by simpa using h2⟩, rfl⟩)
    exact mul_pos (by norm_num) (sub_pos.mpr h)
  have ht := trace_pos hm hn hp
  have hw := hW _ (normalize_witness hH' ht hp)
  rw [Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, he X hH hTr] at hw
  exact (mul_neg_of_pos_of_neg (inv_pos.mpr ht)
    (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (show (f X).re < c from hx)))).not_ge hw

theorem rho_separable_of_witness_nonneg {m n : ℕ} {t : ℝ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (P : Mat m n) (hP : RankThree P)
    (hW : ∀ W : Mat m n, Witness W → 0 ≤ (W * rho P t).trace.re) : Separable (rho P t) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have habs : |t| ≤ 1 := by rwa [abs_of_nonneg ht]
  have hd : 0 < (m : ℝ) * n - 3*t := by
    nlinarith only [hm', hn', (le_abs_self t).trans habs]
  have hd' : (m : ℂ) * n - 3*(t : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  apply separable_of_witness_nonneg hm hn _ _ hW
  · exact (isHermitian_one.sub (hP.1.smul (by simp [isSelfAdjoint_iff]))).smul
      (by simp [isSelfAdjoint_iff])
  · rw [rho, trace_smul, trace_sub, trace_one, trace_smul, hP.2.2]
    simp only [Idx, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, smul_eq_mul]
    rw [mul_comm (t : ℂ) 3, inv_mul_cancel₀ hd']

#print axioms separable_of_witness_nonneg
#print axioms rho_separable_of_witness_nonneg

end RankThreeEndpoint
