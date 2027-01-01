import RankThreeEndpoint.OperatorCore
import RankThreeEndpoint.OrbitCore

noncomputable section
open scoped ComplexOrder
namespace RankThreeEndpoint

/-- Scalar inputs to the 27 rational interval tests. -/
def IntervalBound : Prop :=
  ∀ (d g h δ : ℝ), 0 ≤ d → d ≤ 27/200 → 0 ≤ g →
    (1/2 - Real.sqrt (2/3 * (141/100) * (d * (27/200-d)))) *
      min (1/2 - Real.sqrt (2/3 * (141/100) * (d * (27/200-d)))) (1/2-d) ≤ g →
    0 ≤ h → h ≤ 57/100 * Real.sqrt (d * (27/200-d)) → 0 ≤ δ → δ ≤ d-d^2 →
    d/4 - 7*d^2/4 < crossCost g h δ

theorem yu_budget {d τ v e r δ : ℝ}
    (ht : 0 ≤ τ) (hv : 0 ≤ v) (he : 0 ≤ e) (hd : 0 ≤ δ)
    (hid : δ = d-d^2-τ-τ^2/3-v-e)
    (hr : r = 3*d/2 + (1/2+d)*τ + τ^2/3 - v/2)
    (hu : r ≤ Real.sqrt 3 * δ) :
    0 ≤ d ∧ d ≤ 27/200 ∧ δ ≤ d-d^2 ∧ δ < 12/100 ∧
    e ≤ d*(27/200-d) ∧ v ≤ (141/100)*(d*(27/200-d)) ∧ τ ≤ d*(27/200-d) ∧
    3*δ/2 ≤ r ∧ 7*δ/4-r ≤ d/4-7*d^2/4 := by
  have hd0 : 0 ≤ d := by nlinarith [sq_nonneg τ, sq_nonneg d]
  have hs : Real.sqrt 3 ≤ 1733/1000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hle := hu.trans (mul_le_mul_of_nonneg_right hs hd)
  have ht0 := mul_nonneg hd0 ht
  have hb : e + 100/141*v + τ ≤ d*(27/200-d) := by
    linarith [sq_nonneg τ]
  have hd1 : d ≤ 27/200 := by nlinarith
  have hd2 : δ ≤ d-d^2 := by nlinarith [sq_nonneg τ]
  have hd3 : δ < 12/100 := by nlinarith [sq_nonneg (d-27/200)]
  exact ⟨hd0,hd1,hd2,hd3,by linarith,by linarith,by linarith,
    by linarith [sq_nonneg τ,sq_nonneg d],by linarith [sq_nonneg τ]⟩

theorem yu_zero_rigidity {d τ v e r : ℝ}
    (ht : 0 ≤ τ) (hv : 0 ≤ v) (he : 0 ≤ e)
    (hid : 0 = d-d^2-τ-τ^2/3-v-e)
    (hr : r = 3*d/2 + (1/2+d)*τ + τ^2/3 - v/2) (hu : r ≤ 0) :
    d = 0 ∧ τ = 0 ∧ v = 0 ∧ e = 0 := by
  have hd : 0 ≤ d := by nlinarith [sq_nonneg τ, sq_nonneg d]
  have hd2 : d^2 ≤ 0 := by linarith [sq_nonneg τ, mul_nonneg hd ht]
  have hz : d = 0 := le_antisymm (by nlinarith) hd
  subst d
  exact ⟨rfl, by nlinarith [sq_nonneg τ], by nlinarith [sq_nonneg τ], by nlinarith [sq_nonneg τ]⟩

/-- Data to be constructed from the exterior-square operator and the rank-four
spectral subspace. It does not assert existence for a given witness. -/
structure MomentData (s δ : ℝ) (ι : Type) [Fintype ι] where
  d : ℝ
  v : ℝ
  e : ℝ
  g : ℝ
  h : ℝ
  B : ι → ι → ℝ
  w : ι → ℝ
  ξ : ι → ℝ
  hn : 0 ≤ δ
  hv : 0 ≤ v
  he : 0 ≤ e
  hid : δ = d-d^2-(s-3/2)-(s-3/2)^2/3-v-e
  hr : ∑ i, w i * ξ i = 3*d/2 + (1/2+d)*(s-3/2) + (s-3/2)^2/3 - v/2
  hu : ∑ i, w i * ξ i ≤ Real.sqrt 3 * δ
  hg : 15/100 ≤ g
  hg1 : (1/2 - Real.sqrt (2/3 * (141/100) * (d * (27/200-d)))) *
      min (1/2 - Real.sqrt (2/3 * (141/100) * (d * (27/200-d)))) (1/2-d) ≤ g
  hh : 0 ≤ h
  hh1 : h ≤ 57/100 * Real.sqrt (d * (27/200-d))
  hh2 : h ≤ 4/100
  hb : ∀ i j, 0 ≤ B i j
  hsym : ∀ i j, B i j = B j i
  hrow : ∀ i, ∑ j, B i j = 1
  hw : ∀ i, w i = 0 ∨ w i = 1
  h6 : ∑ i, w i = 6
  hin : ∀ i, w i = 1 → g ≤ |ξ i|
  hout : ∀ i, w i = 0 → |ξ i| ≤ h
  hin1 : ∀ i, w i = 1 → ξ i ≤ (57/100)^2
  hout1 : ∀ i, w i = 0 → -(57/100)*(68/1000) ≤ ξ i
  hOmega : transport B (fun i j => (ξ i + ξ j)^2) ≤ 2*δ^2
  x : ℝ
  T : ℝ
  U : ℝ
  hx : 0 ≤ x
  hTU : T-U = 12-2*leak B w
  hT : T ≤ 4*(4-x)
  hT2 : T ≤ (4-x)^2+x^2
  hU : (4-x)^3/16 ≤ U
  hU0 : 0 ≤ U
  hcompress : x < 1/10 → ∃ q a : ℝ, 19/20 < q ∧ q ≤ 1 ∧ a ≤ δ ∧
    (transport B (fun i j => w i * (ξ i + ξ j)) - q*a)^2 ≤ 12*(1-q^2)*δ^2

theorem moment_rigidity {ι : Type} [Fintype ι] {s δ : ℝ}
    (cert : IntervalBound) (hs : 3/2 ≤ s) (M : MomentData s δ ι) :
    δ = 0 ∧ s = 3/2 ∧ M.d = 0 ∧ M.v = 0 ∧ M.e = 0 := by
  obtain ⟨hd,hD,hδ,hδ1,_,_,_,hr,hr1⟩ := yu_budget (sub_nonneg.mpr hs) M.hv M.he M.hn M.hid M.hr M.hu
  have hz : δ = 0 := by
    by_contra hne
    have hp := lt_of_le_of_ne M.hn (Ne.symm hne)
    have hC := cert M.d M.g M.h δ hd hD (by linarith [M.hg]) M.hg1 M.hh M.hh1 M.hn hδ
    have hM : 0 ≤ M.d/4 - 7*M.d^2/4 := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hD)]
    have hcost := wedge_cross_cost M.hb M.hsym M.hrow M.hw M.h6 M.hin M.hout M.hg M.hh2
      M.hn hδ1.le M.hOmega
    have hleak : leak M.B M.w < 2*δ := by
      apply lt_of_mul_lt_mul_left _ (hM.trans hC.le)
      rw [mul_comm (crossCost _ _ _) (2*δ)]
      exact lt_of_le_of_lt hcost (mul_lt_mul_of_pos_left (lt_of_le_of_lt hr1 hC) (by positivity))
    have hx := quartic_concentration M.hx (by linarith : leak M.B M.w < 24/100) M.hTU
      M.hT M.hT2 M.hU M.hU0
    obtain ⟨q,a,hq,hq1,ha,hc⟩ := M.hcompress hx
    have hupper := compression_upper hp hq hq1 ha hc
    have hlower := wedge_trace_lower M.hb M.hsym M.hrow M.hw M.hin1 M.hout1
    linarith only [hr, hleak, hupper, hlower, hp]
  subst δ
  have hu := M.hu
  have hid := M.hid
  rw [mul_zero] at hu
  obtain ⟨h₁,h₂,h₃,h₄⟩ := yu_zero_rigidity (sub_nonneg.mpr hs) M.hv M.he hid M.hr hu
  exact ⟨rfl,sub_eq_zero.mp h₂,h₁,h₃,h₄⟩

variable {m n : ℕ}

theorem kyFan3_of_moment_data {W : Mat m n} (hw : Witness W) (cert : IntervalBound)
    (liftM : 3/2 ≤ kyFan3 W hw.1.1 → ∃ k : ℕ,
      Nonempty (MomentData (kyFan3 W hw.1.1) (deficit W) (Fin k))) :
    kyFan3 W hw.1.1 ≤ 3/2 ∧ (kyFan3 W hw.1.1 = 3/2 → deficit W = 0) := by
  rcases lt_or_ge (kyFan3 W hw.1.1) (3/2) with hs|hs
  · exact ⟨hs.le,fun h => (hs.ne h).elim⟩
  obtain ⟨k,⟨M⟩⟩ := liftM hs
  have H := moment_rigidity cert hs M
  exact ⟨H.2.1.le, fun _ => H.1⟩

theorem endpoint_pairing {Q W : Mat m n} {t : ℝ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hq : RankThree Q) (hw : Witness W) (ht : 0 ≤ t) (ht2 : t ≤ 2/3)
    (hf : kyFan3 W hw.1.1 ≤ 3/2) : 0 ≤ (W * rho Q t).trace.re := by
  have htr := (projector_trace_le_kyFan3 hm hn hq hw.1.1).trans hf
  have hm1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (m : ℝ) * n - 3*t := by nlinarith
  have den : ((m : ℂ)*n-3*(t : ℂ))⁻¹ = ((((m : ℝ)*n-3*t)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [rho, Matrix.mul_smul, Matrix.trace_smul, mul_sub, mul_one, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_smul, hw.2, smul_eq_mul, smul_eq_mul, den]
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (inv_pos.mpr hd).le (by nlinarith)

theorem abs_equivalences_of_duality_and_bound {Q : Mat m n} {t : ℝ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hq : RankThree Q) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (bell : ∃ W P : Mat m n, Witness W ∧ RankThree P ∧
      (W * P).trace = (3 : ℂ) / 2 ∧ (pt W).PosSemidef)
    (bound : ∀ (W : Mat m n) (hw : Witness W), kyFan3 W hw.1.1 ≤ 3/2)
    (dual : ∀ P : Mat m n, RankThree P →
      (∀ W : Mat m n, Witness W → 0 ≤ (W*rho P t).trace.re) → Separable (rho P t)) :
    (AbsSep (rho Q t) ↔ AbsPPT (rho Q t)) ∧ (AbsPPT (rho Q t) ↔ t ≤ 2/3) := by
  have h1 := ppt_bound_of_bell hm hn hq ht1 (t := t)
  have h2 : t ≤ 2/3 → AbsSep (rho Q t) := by
    intro ht2 U
    rw [orbit_rho]
    apply dual _ (rankThree_orbit hq U)
    intro W hw
    exact endpoint_pairing hm hn (rankThree_orbit hq U) hw ht ht2 (bound W hw)
  exact ⟨⟨absSep_ppt, fun h => h2 (h1 h bell)⟩, ⟨fun h => h1 h bell, fun h => absSep_ppt (h2 h)⟩⟩

#print axioms yu_budget
#print axioms yu_zero_rigidity
#print axioms moment_rigidity
#print axioms kyFan3_of_moment_data
#print axioms endpoint_pairing
#print axioms abs_equivalences_of_duality_and_bound

section Yu

theorem yu_column_penalty (z p : ℝ) :
    z*p ≤ Real.sqrt 3 * p^2 + z^2/(4*Real.sqrt 3) := by
  have hs : 0 < Real.sqrt 3 := by positivity
  rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (z - 2*Real.sqrt 3*p)]

theorem yu_column_elimination {a b c μ ν ρ δ : ℝ}
    (h2 : Real.sqrt 3 < (a+b+c)^2/2 + (Real.sqrt 3-1/2)*(a^2+b^2+c^2) -
      ((a+b)^2+a^2)/(4*Real.sqrt 3))
    (h3 : Real.sqrt 3 < (a+b+c)^2/2 + (Real.sqrt 3-1/2)*(a^2+b^2+c^2) -
      (3*a^2)/(4*Real.sqrt 3))
    (hδ : δ ≤ 1 - (a^2+b^2+c^2) - (μ^2+ν^2+ρ^2))
    (hcols : a*b+a*c+b*c - (a+b+c)*μ ≤ Real.sqrt 3 * δ ∨
      a*b+a*c+b*c - ((a+b)*μ+a*ν) ≤ Real.sqrt 3 * δ ∨
      a*b+a*c+b*c - a*(μ+ν+ρ) ≤ Real.sqrt 3 * δ) :
    a*b+a*c+b*c - (a+b+c)*μ ≤ Real.sqrt 3 * δ := by
  have hu := mul_le_mul_of_nonneg_left hδ (Real.sqrt_nonneg 3)
  rcases hcols with h|h|h
  · exact h
  · rw [add_div] at h2
    linarith only [h,hu,h2,yu_column_penalty (a+b) μ,yu_column_penalty a ν,
      mul_nonneg (Real.sqrt_nonneg 3) (sq_nonneg ρ)]
  · rw [mul_div_assoc] at h3
    linarith only [h,hu,h3,yu_column_penalty a μ,yu_column_penalty a ν,yu_column_penalty a ρ]

#print axioms yu_column_elimination
end Yu
end RankThreeEndpoint
