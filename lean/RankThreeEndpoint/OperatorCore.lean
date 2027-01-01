import RankThreeEndpoint.Defs
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace RankThreeEndpoint

/-- The two oriented off-diagonal blocks are charged together. -/
def crossCost (g h δ : ℝ) : ℝ := 2 * (g - h)^2 - 2 * δ * g + δ^2 / 4

theorem cross_point {x y g h δ : ℝ} (hx : g ≤ |x|) (hy : |y| ≤ h)
    (hg : 15/100 ≤ g) (hh : h ≤ 4/100) (hd : 0 ≤ δ) (hD : δ ≤ 12/100) :
    2 * δ * x - δ^2 / 4 + crossCost g h δ ≤ 2 * (x+y)^2 := by
  have hm : 0 ≤ (|x| - g) * (2 * (|x| + g - 2*h) - 2*δ) :=
    mul_nonneg (by linarith) (by linarith)
  have ht : |x| ≤ |x+y| + |y| := by simpa using abs_sub (x+y) y
  have hz : (|x| - h)^2 ≤ |x+y|^2 := by
    apply pow_le_pow_left₀ <;> linarith
  rw [sq_abs] at hz
  unfold crossCost
  linarith [mul_le_mul_of_nonneg_left (le_abs_self x) hd]

def transport {ι : Type} [Fintype ι] (B : ι → ι → ℝ) (f : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, B i j * f i j

section Transport
variable {ι : Type} [Fintype ι] {B : ι → ι → ℝ}

theorem transport_swap (hs : ∀ i j, B i j = B j i) (f : ι → ι → ℝ) :
    transport B (fun i j => f j i) = transport B f := by
  unfold transport
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]

theorem transport_row (hr : ∀ i, ∑ j, B i j = 1) (f : ι → ℝ) :
    transport B (fun i _ => f i) = ∑ i, f i := by
  simp [transport, ← Finset.sum_mul, hr]

theorem transport_pair (hb : ∀ i j, 0 ≤ B i j) (hs : ∀ i j, B i j = B j i)
    (f q : ι → ι → ℝ) (hp : ∀ i j, f i j + f j i ≤ q i j + q j i) :
    transport B f ≤ transport B q := by
  have he : transport B f + transport B (fun i j => f j i) ≤
      transport B q + transport B (fun i j => q j i) := by
    simp only [transport, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (hp i j) (hb i j)
  rw [transport_swap hs f, transport_swap hs q] at he
  linarith

def leak (B : ι → ι → ℝ) (w : ι → ℝ) : ℝ := transport B fun i j => w i * (1-w j)

theorem transport_cost (hr : ∀ i, ∑ j, B i j = 1) (w ξ : ι → ℝ) (a b c : ℝ) :
    transport B (fun i j => a * (w i * ξ i) + b * w i + c * (w i * (1-w j))) =
    a * (∑ i, w i * ξ i) + b * (∑ i, w i) + c * leak B w := by
  have H : ∀ i j, B i j * (a * (w i * ξ i) + b * w i + c * (w i * (1-w j))) =
      a * (B i j * (w i * ξ i)) + b * (B i j * w i) + c * (B i j * (w i * (1-w j))) :=
    fun _ _ => by ring
  unfold leak transport
  simp only [H, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hr, one_mul]

theorem wedge_cross_cost {w ξ : ι → ℝ} {g h δ : ℝ}
    (hb : ∀ i j, 0 ≤ B i j) (hs : ∀ i j, B i j = B j i) (hr : ∀ i, ∑ j, B i j = 1)
    (hw : ∀ i, w i = 0 ∨ w i = 1) (h6 : ∑ i, w i = 6)
    (hin : ∀ i, w i = 1 → g ≤ |ξ i|) (hout : ∀ i, w i = 0 → |ξ i| ≤ h)
    (hg : 15/100 ≤ g) (hh : h ≤ 4/100) (hd : 0 ≤ δ) (hD : δ ≤ 12/100)
    (hn : transport B (fun i j => (ξ i + ξ j)^2) ≤ 2 * δ^2) :
    crossCost g h δ * leak B w ≤ 2 * δ * (7*δ/4 - ∑ i, w i * ξ i) := by
  have H : 2 * δ * (∑ i, w i * ξ i) + (-(δ^2) / 4) * (∑ i, w i) +
      crossCost g h δ * leak B w ≤ 2 * δ^2 := by
    rw [← transport_cost hr w ξ]
    apply le_trans _ hn
    apply transport_pair hb hs
    intro i j
    rcases hw i with h1|h1 <;> rcases hw j with h2|h2 <;> rw [h1,h2]
    · nlinarith [sq_nonneg (ξ i + ξ j)]
    · linarith [cross_point (hin j h2) (hout i h1) hg hh hd hD]
    · linarith [cross_point (hin i h1) (hout j h2) hg hh hd hD]
    · nlinarith [sq_nonneg (ξ i + ξ j - δ/2)]
  rw [h6] at H
  linarith

theorem wedge_trace_lower {w ξ : ι → ℝ}
    (hb : ∀ i j, 0 ≤ B i j) (hs : ∀ i j, B i j = B j i) (hr : ∀ i, ∑ j, B i j = 1)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hin : ∀ i, w i = 1 → ξ i ≤ (57/100)^2)
    (hout : ∀ i, w i = 0 → -(57/100)*(68/1000) ≤ ξ i) :
    2 * (∑ i, w i * ξ i) - (36366/100000) * leak B w ≤
      transport B (fun i j => w i * (ξ i + ξ j)) := by
  have H := transport_cost hr w ξ 2 0 (-(36366/100000))
  rw [zero_mul, add_zero, neg_mul, ← sub_eq_add_neg] at H
  rw [← H]
  apply transport_pair hb hs
  intro i j
  rcases hw i with h1|h1 <;> rcases hw j with h2|h2 <;> rw [h1,h2]
  · linarith
  · linarith [hin j h2, hout i h1]
  · linarith [hin i h1, hout j h2]
  · linarith

end Transport

/-- Quartic comparison for a rank-four projection. -/
theorem quartic_concentration {x l T U : ℝ} (_hx : 0 ≤ x) (hl : l < 24/100)
    (hid : T-U = 12-2*l) (hT : T ≤ 4 * (4-x))
    (hT2 : T ≤ (4-x)^2 + x^2) (hU : (4-x)^3/16 ≤ U) (hU0 : 0 ≤ U) :
    x < 1/10 := by
  have hx1 : x ≤ 6/5 := by linarith
  by_contra! H
  have hz : 0 ≤ (x-1/10) * (5 - 5/4*(x+1/10) - (x^2+x/10+1/100)/16) := by
    apply mul_nonneg (by linarith)
    nlinarith [sq_nonneg x]
  linarith

theorem rectangle_minor {a b c d : ℝ} (ha : 9/10 ≤ a) (hb : 9/10 ≤ b)
    (hc : c ≤ 1) (hd : d ≤ 1/10) (hd0 : 0 ≤ d) (hm : (a*b-c*d)^2 ≤ 4/10) : False := by
  have h : 71/100 ≤ a*b-c*d := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr hc) hd0]
  nlinarith [sq_nonneg (a*b-c*d-71/100)]

theorem compression_upper {q δ f a : ℝ} (hd : 0 < δ) (hq : 19/20 < q) (hq1 : q ≤ 1)
    (ha : a ≤ δ) (hc : (f-q*a)^2 ≤ 12 * (1-q^2) * δ^2) : f < 21*δ/10 := by
  have hqa : q*a ≤ δ := by nlinarith
  have he : 12 * (1-q^2) ≤ 117/100 := by nlinarith
  have ht := mul_le_mul_of_nonneg_right he (sq_nonneg δ)
  by_contra! H
  have h : 11*δ/10 ≤ f-q*a := by linarith
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 11*δ/10) h 2
  nlinarith [sq_pos_of_pos hd]

#print axioms wedge_cross_cost
#print axioms wedge_trace_lower
#print axioms quartic_concentration
#print axioms rectangle_minor
#print axioms compression_upper


/-- A dual transport potential replaces the doubly stochastic decomposition.
The threshold y is the magnitude of the third most negative product. -/
def outerPotential (t y x u v : ℝ) : ℝ := u * (2*t*(x-y)-t^2) + v * (2*t*(x+y))

theorem outer_point {x z t y u v U V : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y)
    (hu : u = 0 ∨ u = 1) (hU : U = 0 ∨ U = 1)
    (hv : v = 0 ∧ -y ≤ x ∨ v = 1 ∧ x ≤ -y ∧ u = 0)
    (hV : V = 0 ∧ -y ≤ z ∨ V = 1 ∧ z ≤ -y ∧ U = 0) :
    outerPotential t y x u v + outerPotential t y z U V ≤ (x+z)^2 := by
  unfold outerPotential
  have ht1 : ∀ w : ℝ, -y ≤ w → 0 ≤ t * (w+y) :=
    fun w hw => mul_nonneg ht (by linarith)
  have ht2 : ∀ w : ℝ, w ≤ -y → t * (w+y) ≤ 0 :=
    fun w hw => mul_nonpos_of_nonneg_of_nonpos ht (by linarith)
  rcases hv with ⟨rfl,hx⟩|⟨rfl,hx,rfl⟩ <;> rcases hV with ⟨rfl,hz⟩|⟨rfl,hz,rfl⟩
  · rcases hu with rfl|rfl <;> rcases hU with rfl|rfl <;>
      linarith [sq_nonneg (x+z-t), sq_nonneg (x+z), sq_nonneg t,
        mul_nonneg ht hy, ht1 x hx, ht1 z hz]
  · rcases hu with rfl|rfl <;> linarith [sq_nonneg (x+z-t), sq_nonneg (x+z), ht2 z hz]
  · rcases hU with rfl|rfl <;> linarith [sq_nonneg (x+z-t), sq_nonneg (x+z), ht2 x hx]
  · linarith [sq_nonneg (x+z), ht2 x hx, ht2 z hz]

theorem reverse_product {ι : Type} [Fintype ι] {B : ι → ι → ℝ} {ξ u v : ι → ℝ} {y δ : ℝ}
    (hb : ∀ i j, 0 ≤ B i j) (hs : ∀ i j, B i j = B j i) (hr : ∀ i, ∑ j, B i j = 1)
    (hu : ∀ i, u i = 0 ∨ u i = 1) (hu3 : ∑ i, u i = 3) (hv3 : ∑ i, v i = 3)
    (hy : 0 ≤ y) (hd : 0 ≤ δ)
    (hv : ∀ i, v i = 0 ∧ -y ≤ ξ i ∨ v i = 1 ∧ ξ i ≤ -y ∧ u i = 0)
    (hn : transport B (fun i j => (ξ i + ξ j)^2) ≤ 2*δ^2) :
    ∑ i, (u i+v i)*ξ i ≤ Real.sqrt 3 * δ := by
  let r := ∑ i, (u i+v i)*ξ i
  by_cases H : r ≤ 0
  · exact H.trans (by positivity)
  let t := r/3
  have ht : 0 ≤ t := by unfold t; linarith
  let φ := fun i => outerPotential t y (ξ i) (u i) (v i)
  have hp : transport B (fun i j => 2*φ i) ≤ 2*δ^2 := by
    apply le_trans _ hn
    apply transport_pair hb hs
    intro i j
    have H0 : φ i + φ j ≤ (ξ i+ξ j)^2 := outer_point ht hy (hu i) (hu j) (hv i) (hv j)
    linarith
  have hsum : (∑ i, 2*φ i) = 4*t*r-6*t^2 := by
    have he : ∀ i, 2*φ i = 4*t*((u i+v i)*ξ i) - (4*t*y+2*t^2)*u i + (4*t*y)*v i := by
      intro i
      unfold φ outerPotential
      ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu3, hv3]
    unfold r
    ring
  rw [transport_row hr (fun i => 2*φ i), hsum] at hp
  unfold t at hp
  have hh : (Real.sqrt 3 * δ)^2 = 3*δ^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  change r ≤ _
  by_contra! h
  have hp0 : 0 ≤ Real.sqrt 3 * δ := by positivity
  nlinarith [sq_nonneg (r - Real.sqrt 3 * δ), mul_pos (sub_pos.mpr h) (show 0 < r+Real.sqrt 3*δ by linarith)]

theorem holder_four {ι : Type} [Fintype ι] {C : ι → ℝ} (hn : ∀ i, 0 ≤ C i)
    (hs : ∑ i, C i = 4) : (∑ i, (C i)^2)^3 ≤ 16 * ∑ i, (C i)^4 := by
  let t := (∑ i, (C i)^2)/4
  have ht : 0 ≤ t := by unfold t; positivity
  have hi : ∀ i, 3*t^2*(C i)^2-2*t^3*C i ≤ (C i)^4 := by
    intro i
    have := mul_nonneg (mul_nonneg (hn i) (sq_nonneg (C i-t)))
      (show 0 ≤ C i + 2*t from add_nonneg (hn i) (by positivity))
    linarith
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs] at H
  unfold t at H
  linarith

theorem rectangle_closed {m n : ℕ} (C : Fin m → Fin n → ℝ) (S : Fin m → Fin n → Prop)
    (hn : ∀ i j, 0 ≤ C i j) (hu : ∀ i j, C i j ≤ 1)
    (hin : ∀ i j, S i j → 9/10 ≤ C i j) (hout : ∀ i j, ¬ S i j → C i j ≤ 1/10)
    (hminor : ∀ i j k l, (C i j*C k l-C i l*C k j)^2 ≤ 4/10) :
    ∀ i j, S i j ↔ (∃ l, S i l) ∧ (∃ k, S k j) := by
  intro i j
  constructor
  · exact fun h => ⟨⟨j,h⟩, ⟨i,h⟩⟩
  · rintro ⟨⟨l,hil⟩, ⟨k,hkj⟩⟩
    by_contra h
    exact rectangle_minor (hin i l hil) (hin k j hkj) (hu k l) (hout i j h) (hn i j)
      (by rw [mul_comm (C k l) (C i j)]; exact hminor i l k j)

#print axioms reverse_product
#print axioms holder_four
#print axioms rectangle_closed

section QuarticIndices
open Matrix
variable {m n : ℕ}

def realign (E : Mat m n) : Matrix (Idx m m) (Idx n n) ℂ :=
  fun i j => E (i.1, j.1) (i.2, j.2)

abbrev Four (α β : Type) := (α × α) × (β × β)

def tracePath {α β : Type} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (B : Matrix β α ℂ) (u : Four α β) : ℂ :=
  A u.1.1 u.2.1 * B u.2.1 u.1.2 * A u.1.2 u.2.2 * B u.2.2 u.1.1

theorem trace_four_path {α β : Type} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (B : Matrix β α ℂ) :
    ((A * B) * (A * B)).trace = ∑ u, tracePath A B u := by
  simp only [trace, diag_apply, Matrix.mul_apply, tracePath, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

abbrev Quad (m n : ℕ) := Four (Idx m n) (Idx m n)

def realignPerm (m n : ℕ) : Quad m n ≃ Four (Idx m m) (Idx n n) where
  toFun := fun ⟨⟨⟨i,a⟩,⟨k,c⟩⟩,⟨⟨j,b⟩,⟨l,d⟩⟩⟩ => (((i,j),(k,l)),((a,b),(c,d)))
  invFun := fun ⟨⟨⟨i,j⟩,⟨k,l⟩⟩,⟨⟨a,b⟩,⟨c,d⟩⟩⟩ => (((i,a),(k,c)),((j,b),(l,d)))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def transposePerm (m n : ℕ) : Quad m n ≃ Quad m n where
  toFun := fun ⟨⟨⟨i,a⟩,⟨k,c⟩⟩,⟨⟨j,b⟩,⟨l,d⟩⟩⟩ => (((i,b),(k,d)),((j,a),(l,c)))
  invFun := fun ⟨⟨⟨i,a⟩,⟨k,c⟩⟩,⟨⟨j,b⟩,⟨l,d⟩⟩⟩ => (((i,b),(k,d)),((j,a),(l,c)))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

abbrev Twice (m n : ℕ) := Idx m n × Idx m n

def swapA (u : Twice m n) : Twice m n := ((u.2.1,u.1.2),(u.1.1,u.2.2))

def pairEntry (E : Mat m n) (x y : Twice m n) : ℂ := E x.1 y.1 * E x.2 y.2

def altEntry (E : Mat m n) (x y : Twice m n) : ℂ :=
  (pairEntry E x y - pairEntry E x y.swap) / 2

def wedgeReturn (E : Mat m n) : ℂ :=
  ∑ u : Quad m n, altEntry E u.1 u.2 * altEntry E (swapA u.2) (swapA u.1)

theorem quartic_realignment {E : Mat m n} (he : E.IsHermitian) :
    2 * wedgeReturn E = ((realign E * (realign E)ᴴ) * (realign E * (realign E)ᴴ)).trace -
      ((pt E * pt E) * (pt E * pt E)).trace := by
  let f := fun u : Quad m n => pairEntry E u.1 u.2 *
    (pairEntry E (swapA u.2) (swapA u.1) - pairEntry E (swapA u.2) (swapA u.1).swap)
  let e : Quad m n ≃ Quad m n := Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)
  have h1 : 2 * wedgeReturn E = ∑ u, f u := by
    have hr : (∑ u, f (e u)) = ∑ u, f u := Equiv.sum_comp e f
    have hp : ∀ u : Quad m n, 4 * (altEntry E u.1 u.2 * altEntry E (swapA u.2) (swapA u.1)) =
        f u + f (e u) := by
      rintro ⟨⟨⟨i,a⟩,⟨k,c⟩⟩,⟨⟨j,b⟩,⟨l,d⟩⟩⟩
      simp [f, e, altEntry, pairEntry, swapA]
      ring
    have hz := Finset.sum_congr (s₁ := Finset.univ) rfl fun u _ => hp u
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hr] at hz
    unfold wedgeReturn
    linear_combination hz/2
  rw [h1, trace_four_path, trace_four_path,
    ← Equiv.sum_comp (realignPerm m n) (tracePath (realign E) (realign E)ᴴ),
    ← Equiv.sum_comp (transposePerm m n) (tracePath (pt E) (pt E)), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨⟨⟨i,a⟩,⟨k,c⟩⟩,⟨⟨j,b⟩,⟨l,d⟩⟩⟩ _
  have hh : ∀ i j, star (E i j) = E j i := fun i j => he.apply j i
  simp [f, tracePath, realignPerm, transposePerm, pairEntry, swapA, realign, pt, hh]
  ring

#print axioms quartic_realignment
end QuarticIndices
end RankThreeEndpoint
