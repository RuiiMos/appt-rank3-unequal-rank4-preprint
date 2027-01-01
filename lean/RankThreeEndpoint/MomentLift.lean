import RankThreeEndpoint.BellRigidity
import RankThreeEndpoint.GeometricLift

noncomputable section
open scoped ComplexOrder
namespace RankThreeEndpoint
namespace Lift

def signPair (i : Fin 6) : ℝ := if i.val < 3 then 1/4 else -1/4

def reflect6 (i j : Fin 6) : ℝ := if j = i.rev then 1 else 0

theorem sign_rev (i : Fin 6) : signPair i + signPair i.rev = 0 := by
  have h : i.rev.val = 6 - (i.val + 1) := rfl
  by_cases hi : i.val < 3
  · have hh : ¬ i.rev.val < 3 := by omega
    simp only [signPair, hi, hh, ↓reduceIte]; ring
  · have hh : i.rev.val < 3 := by omega
    simp only [signPair, hi, hh, ↓reduceIte]; ring

theorem reflect_transport (f : Fin 6 → Fin 6 → ℝ) :
    transport reflect6 f = ∑ i, f i i.rev := by
  simp [transport,reflect6,ite_mul]

theorem bell_moments : Nonempty (MomentData (3/2) 0 (Fin 6)) := by
  refine ⟨{
    d := 0, v := 0, e := 0, g := 1/4, h := 0
    B := reflect6, w := fun _ => 1, ξ := signPair
    hn := le_rfl, hv := le_rfl, he := le_rfl, hid := by norm_num
    hr := ?_, hu := ?_, hg := by norm_num, hg1 := by norm_num
    hh := le_rfl, hh1 := by norm_num, hh2 := by norm_num
    hb := ?_, hsym := ?_, hrow := ?_, hw := fun _ => Or.inr rfl, h6 := by norm_num
    hin := ?_, hout := ?_, hin1 := ?_, hout1 := ?_, hOmega := ?_
    x := 0, T := 16, U := 4, hx := le_rfl, hTU := ?_
    hT := by norm_num, hT2 := by norm_num, hU := by norm_num, hU0 := by norm_num
    hcompress := ?_ }⟩
  · norm_num [signPair, Fin.sum_univ_succ]
  · norm_num [signPair, Fin.sum_univ_succ]
  · intro i j
    unfold reflect6
    split <;> norm_num
  · intro i j
    have h : j = i.rev ↔ i = j.rev := by
      constructor <;> intro he <;> rw [he, Fin.rev_rev]
    simp only [reflect6,h]
  · intro i; simp [reflect6]
  · intro i _; unfold signPair; split <;> norm_num
  · intro i h; norm_num at h
  · intro i _; unfold signPair; split <;> norm_num
  · intro i h; norm_num at h
  · simp [reflect_transport, sign_rev]
  · norm_num [leak,reflect_transport]
  · intro _
    refine ⟨1,0,by norm_num,le_rfl,le_rfl,?_⟩
    simp [reflect_transport,sign_rev]

#print axioms bell_moments
end Lift

theorem bp_to_moment_data_zero {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {W : Mat m n}
    (hw : Witness W) (hs : 3/2 ≤ kyFan3 W hw.1.1) (hd : deficit W = 0) :
    ∃ k : ℕ, Nonempty (MomentData (kyFan3 W hw.1.1) (deficit W) (Fin k)) := by
  have he := le_antisymm (zero_deficit_kyFan hm hn hw hd) hs
  rw [he, hd]
  exact ⟨6,Lift.bell_moments⟩

#print axioms bp_to_moment_data_zero

namespace Lift
open Matrix
variable {m n : ℕ} {ι : Type} [Fintype ι]

def swapEquiv (m n : ℕ) : Twice m n ≃ Twice m n := ⟨swapA,swapA,fun _ => rfl, fun _ => rfl⟩

theorem reflect_mul (A B : DMat m n) : reflectA (A*B) = reflectA A * reflectA B :=
  (Matrix.submatrix_mul_equiv A B _ (swapEquiv m n) _).symm

theorem reflect_invol (A : DMat m n) : reflectA (reflectA A) = A := rfl

theorem reflect_sum (A : ι → DMat m n) : reflectA (∑ i, A i) = ∑ i, reflectA (A i) := by
  apply Matrix.ext
  intro i j
  simp [reflectA, Matrix.sum_apply]

theorem reflect_one : reflectA (alt (1 : Mat m n)) = alt 1 := by
  have h : loc (1 : Local m) (1 : Local n) = 1 := Matrix.one_kronecker_one
  rw [← h]; exact reflect_loc _ _

def coupling (P : ι → DMat m n) (i j : ι) : ℝ := (P i * reflectA (P j)).trace.re

omit [Fintype ι] in
theorem coupling_symm (P : ι → DMat m n) (i j : ι) : coupling P i j = coupling P j i := by
  unfold coupling
  rw [reflect_trace, Matrix.trace_mul_comm]

omit [Fintype ι] in
theorem coupling_pos (P : ι → DMat m n) (hp : ∀ i, (P i).IsHermitian)
    (hi : ∀ i, P i * P i = P i) (i j : ι) : 0 ≤ coupling P i j := by
  have he := Matrix.posSemidef_conjTranspose_mul_self (P j)
  rw [(hp j).eq,hi] at he
  have ht := ((he.submatrix swapA).conjTranspose_mul_mul_same (P i)).trace_nonneg
  rw [(hp i).eq,Matrix.trace_mul_cycle,hi] at ht
  exact (Complex.nonneg_iff.mp ht).1

theorem coupling_row (P : ι → DMat m n) (h1 : ∑ i, P i = alt (1 : Mat m n))
    (ht : ∀ i, (P i).trace = 1) (ha : ∀ i, P i * alt (1 : Mat m n) = P i) (i : ι) :
    ∑ j, coupling P i j = 1 := by
  unfold coupling
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, ← reflect_sum, h1,
    reflect_one,ha,ht,Complex.one_re]

def liftDiag (P : ι → DMat m n) (a : ι → ℝ) := ∑ i, (a i : ℂ) • P i

theorem coupling_cross (P : ι → DMat m n) (a b : ι → ℝ) :
    (liftDiag P a * reflectA (liftDiag P b)).trace.re =
      transport (coupling P) (fun i j => a i * b j) := by
  unfold liftDiag transport coupling
  rw [reflect_sum,Finset.sum_mul,Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : reflectA ((b j : ℂ) • P j) = (b j : ℂ) • reflectA (P j) := rfl
  rw [h, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul]
  simp [Complex.mul_re]; ring

theorem liftDiag_pair (P : ι → DMat m n) (a b : ι → ℝ)
    (ht : ∀ i, (P i).trace = 1) (he : ∀ i, P i * liftDiag P b = (b i : ℂ) • P i) :
    (liftDiag P a * liftDiag P b).trace.re = ∑ i, a i * b i := by
  unfold liftDiag at *
  rw [Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul,he,Matrix.trace_smul,Matrix.trace_smul,ht,smul_eq_mul,smul_eq_mul]
  simp [Complex.mul_re]

theorem liftDiag_eigen [DecidableEq ι] (P : ι → DMat m n)
    (he : ∀ i j, P i * P j = if i=j then P i else 0) (a : ι → ℝ) (i : ι) :
    P i * liftDiag P a = (a i : ℂ) • P i := by
  simp [liftDiag, Finset.mul_sum,he,smul_ite]

theorem coupling_omega [DecidableEq ι] (P : ι → DMat m n) (ξ : ι → ℝ)
    (ht : ∀ i, (P i).trace = 1) (he : ∀ i j, P i * P j = if i=j then P i else 0)
    (hr : ∀ i, ∑ j, coupling P i j = 1) (W : Mat m n) (hW : alt W = liftDiag P ξ) :
    (omegaMat W * omegaMat W).trace.re = transport (coupling P) (fun i j => (ξ i+ξ j)^2) := by
  have h1 := liftDiag_pair P ξ ξ ht (liftDiag_eigen P he ξ)
  have h2 := coupling_cross P ξ ξ
  have h3 := transport_row hr (fun i => ξ i*ξ i)
  have h4 := transport_swap (coupling_symm P) (fun i _ => ξ i*ξ i)
  have h5 : transport (coupling P) (fun i j => (ξ i + ξ j)^2) =
      transport (coupling P) (fun i _ => ξ i*ξ i) +
      2 * transport (coupling P) (fun i j => ξ i*ξ j) +
      transport (coupling P) (fun _ j => ξ j*ξ j) := by
    simp only [transport, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [omegaMat, hW,add_mul,mul_add,mul_add,Matrix.trace_add,Matrix.trace_add,
    Matrix.trace_add,reflect_trace (reflectA _), reflect_invol,Matrix.trace_mul_comm (reflectA _),
    Complex.add_re,Complex.add_re,Complex.add_re,h1,h2,h5,h4,h3]
  ring

theorem coupling_first [DecidableEq ι] (P : ι → DMat m n) (ξ w : ι → ℝ)
    (ht : ∀ i, (P i).trace = 1) (he : ∀ i j, P i * P j = if i=j then P i else 0)
    (hr : ∀ i, ∑ j, coupling P i j = 1) (W E : Mat m n) (hW : alt W = liftDiag P ξ)
    (hE : alt E = liftDiag P w) :
    (alt E * omegaMat W).trace.re = transport (coupling P) (fun i j => w i*(ξ i+ξ j)) := by
  rw [omegaMat,hW,hE,mul_add,Matrix.trace_add,Complex.add_re,
    liftDiag_pair P w ξ ht (liftDiag_eigen P he ξ),coupling_cross,
    ← transport_row hr (fun i => w i*ξ i)]
  simp only [transport, mul_add, Finset.sum_add_distrib]

theorem coupling_leak (P : ι → DMat m n) (w : ι → ℝ)
    (hr : ∀ i, ∑ j, coupling P i j = 1) (hw : ∑ i, w i = 6)
    (E : Mat m n) (hE : alt E = liftDiag P w) :
    (wedgeReturn E).re = 6 - leak (coupling P) w := by
  rw [wedge_return_trace,hE,coupling_cross,← hw, ← transport_row hr w]
  simp only [leak, transport, mul_sub, mul_one, Finset.sum_sub_distrib,sub_sub_cancel]

#print axioms coupling_omega
#print axioms coupling_first
#print axioms coupling_leak
end Lift

namespace Lift
open Matrix
variable {m n : ℕ} {k : ℕ}

structure SpectralTransport (W : Mat m n) (s : ℝ) (k : ℕ) where
  E : Mat m n
  herm : E.IsHermitian
  idem : E*E=E
  tr : E.trace=4
  P : Fin k → DMat m n
  hp : ∀ i, (P i).IsHermitian
  prod : ∀ i j, P i * P j = if i=j then P i else 0
  trP : ∀ i, (P i).trace=1
  sumP : ∑ i, P i = alt (1 : Mat m n)
  unitP : ∀ i, P i * alt (1 : Mat m n) = P i
  ξ : Fin k → ℝ
  w : Fin k → ℝ
  hW : alt W = liftDiag P ξ
  hE : alt E = liftDiag P w
  hw : ∀ i, w i = 0 ∨ w i = 1
  h6 : ∑ i, w i = 6
  d : ℝ
  v : ℝ
  e : ℝ
  hv : 0 ≤ v
  he : 0 ≤ e
  hid : deficit W = d-d^2-(s-3/2)-(s-3/2)^2/3-v-e
  hr : ∑ i, w i * ξ i = 3*d/2+(1/2+d)*(s-3/2)+(s-3/2)^2/3-v/2
  hu : ∑ i, w i * ξ i ≤ Real.sqrt 3 * deficit W
  g : ℝ
  h : ℝ
  hg : 15/100 ≤ g
  hg1 : (1/2 - Real.sqrt (2/3*(141/100)*(d*(27/200-d)))) *
    min (1/2 - Real.sqrt (2/3*(141/100)*(d*(27/200-d)))) (1/2-d) ≤ g
  hh : 0 ≤ h
  hh1 : h ≤ 57/100 * Real.sqrt (d*(27/200-d))
  hh2 : h ≤ 4/100
  hin : ∀ i, w i = 1 → g ≤ |ξ i|
  hout : ∀ i, w i = 0 → |ξ i| ≤ h
  hin1 : ∀ i, w i = 1 → ξ i ≤ (57/100)^2
  hout1 : ∀ i, w i = 0 → -(57/100)*(68/1000) ≤ ξ i

theorem transport_to_moment {W : Mat m n} (hw : Witness W) (hd : 0 < deficit W)
    (S : SpectralTransport W (kyFan3 W hw.1.1) k)
    (hM : (omegaMat W * omegaMat W).trace.re ≤ 2*deficit W^2) :
    Nonempty (MomentData (kyFan3 W hw.1.1) (deficit W) (Fin k)) := by
  have hr := coupling_row S.P S.sumP S.trP S.unitP
  obtain ⟨x,T,U,hx,hTU,hT,hT2,hU,hU0,hcompress⟩ := geometry_lift hw hd S.herm S.idem S.tr hM
  refine ⟨{
    d := S.d, v := S.v, e := S.e, g := S.g, h := S.h
    B := coupling S.P, w := S.w, ξ := S.ξ
    hn := deficit_nonneg hw, hv := S.hv, he := S.he, hid := S.hid, hr := S.hr, hu := S.hu
    hg := S.hg, hg1 := S.hg1, hh := S.hh, hh1 := S.hh1, hh2 := S.hh2
    hb := coupling_pos S.P S.hp (fun i => by simpa using S.prod i i)
    hsym := coupling_symm S.P, hrow := hr, hw := S.hw, h6 := S.h6
    hin := S.hin, hout := S.hout, hin1 := S.hin1, hout1 := S.hout1
    hOmega := ?_, x := x, T := T, U := U, hx := hx, hTU := ?_
    hT := hT, hT2 := hT2, hU := hU, hU0 := hU0, hcompress := ?_ }⟩
  · rw [← coupling_omega S.P S.ξ S.trP S.prod hr W S.hW]
    exact hM
  · rw [coupling_leak S.P S.w hr S.h6 S.E S.hE] at hTU
    linarith
  · intro hx
    rw [coupling_first S.P S.ξ S.w S.trP S.prod hr W S.E S.hW S.hE] at hcompress
    exact hcompress hx

#print axioms transport_to_moment
end Lift

theorem bp_to_moment_data_of_transport {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {W : Mat m n}
    (hw : Witness W) (hs : 3/2 ≤ kyFan3 W hw.1.1)
    (hM : 0 < deficit W → (Lift.omegaMat W * Lift.omegaMat W).trace.re ≤ 2*deficit W^2)
    (hS : 0 < deficit W → ∃ k, Nonempty (Lift.SpectralTransport W (kyFan3 W hw.1.1) k)) :
    ∃ k : ℕ, Nonempty (MomentData (kyFan3 W hw.1.1) (deficit W) (Fin k)) := by
  by_cases hd : deficit W = 0
  · exact bp_to_moment_data_zero hm hn hw hs hd
  have hp : 0 < deficit W := lt_of_le_of_ne (deficit_nonneg hw) (Ne.symm hd)
  obtain ⟨k,⟨S⟩⟩ := hS hp
  exact ⟨k,Lift.transport_to_moment hw hp S (hM hp)⟩

#print axioms bp_to_moment_data_of_transport

namespace Lift
open Matrix
variable {m n d : ℕ}
abbrev Edges (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}
def support2 (e : Fin d ≃ Idx m n) (p : Edges d) : Finset (Idx m n) := {e p.val.1,e p.val.2}
theorem supp_ne (e : Fin d ≃ Idx m n) (p : Edges d) : e p.val.1 ≠ e p.val.2 := e.injective.ne p.property.ne

theorem support_pair (e : Fin d ≃ Idx m n) (p : Edges d) (a b : Idx m n) (hab : a ≠ b) :
    a ∈ support2 e p ∧ b ∈ support2 e p ↔
      (a = e p.val.1 ∧ b = e p.val.2) ∨ (a = e p.val.2 ∧ b = e p.val.1) := by
  simp only [support2,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨h|h,k|k⟩
    · exact (hab (h.trans k.symm)).elim
    · exact Or.inl ⟨h,k⟩
    · exact Or.inr ⟨h,k⟩
    · exact (hab (h.trans k.symm)).elim
  · rintro (⟨h,k⟩|⟨h,k⟩)
    · exact ⟨Or.inl h,Or.inr k⟩
    · exact ⟨Or.inr h,Or.inl k⟩

theorem edge_unique (e : Fin d ≃ Idx m n) (p q : Edges d)
    (h : e p.val.1 ∈ support2 e q) (k : e p.val.2 ∈ support2 e q) : p = q := by
  have he := (support_pair e q _ _ (supp_ne e p)).mp ⟨h,k⟩
  simp only [e.apply_eq_iff_eq] at he
  rcases he with h|h
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · have h1 := p.property
    rw [h.1,h.2] at h1
    exact (not_lt_of_ge q.property.le h1).elim

theorem edge_exists (e : Fin d ≃ Idx m n) (a b : Idx m n) (hab : a ≠ b) :
    ∃ p : Edges d, a ∈ support2 e p ∧ b ∈ support2 e p := by
  rcases lt_or_gt_of_ne (e.symm.injective.ne hab) with h|h
  · exact ⟨⟨(e.symm a,e.symm b),h⟩,by simp [support2],by simp [support2]⟩
  · exact ⟨⟨(e.symm b,e.symm a),h⟩,by simp [support2],by simp [support2]⟩

def edgeProd (f : Fin d → ℝ) (p : Edges d) := f p.val.1 * f p.val.2

def indexedD (e : Fin d ≃ Idx m n) (f : Fin d → ℝ) : Mat m n :=
  diagonal (fun i => (f (e.symm i) : ℂ))

theorem diag_alt_entry (f : Idx m n → ℂ) (a b : Idx m n) (j : Twice m n) :
    alt (diagonal f) (a,b) j = f a * f b * alt (1 : Mat m n) (a,b) j := by
  rcases j with ⟨u,v⟩
  simp only [alt,Matrix.of_apply,altEntry,pairEntry,Prod.swap,Matrix.diagonal_apply,Matrix.one_apply]
  split_ifs <;> ring

theorem alt_zero_repeat (W : Mat m n) (a : Idx m n) (j : Twice m n) : alt W (a,a) j = 0 := by
  simp only [alt,Matrix.of_apply,altEntry,pairEntry,Prod.swap]; ring

theorem edge_mask_zero (e : Fin d ≃ Idx m n) {p : Edges d} (a b : Idx m n)
    (h : ¬ (a ∈ support2 e p ∧ b ∈ support2 e p)) (j : Twice m n) :
    alt (mask (support2 e p)) (a,b) j = 0 := by
  unfold mask
  rw [diag_alt_entry]
  by_cases ha : a ∈ support2 e p
  · have hb : b ∉ support2 e p := fun hb => h ⟨ha,hb⟩
    simp [hb]
  · simp [ha]

theorem edge_diag (e : Fin d ≃ Idx m n) (f : Fin d → ℝ) :
    alt (indexedD e f) = liftDiag (fun p => alt (mask (support2 e p))) (edgeProd f) := by
  apply Matrix.ext
  rintro ⟨a,b⟩ j
  unfold liftDiag
  rw [Matrix.sum_apply]
  by_cases hab : a = b
  · subst b; simp [Matrix.smul_apply,alt_zero_repeat]
  obtain ⟨p,ha,hb⟩ := edge_exists e a b hab
  rw [Finset.sum_eq_single p]
  · unfold indexedD mask
    simp only [Matrix.smul_apply,smul_eq_mul,diag_alt_entry]
    have hm : (f (e.symm a) : ℂ) * f (e.symm b) = (edgeProd f p : ℂ) := by
      rcases (support_pair e p a b hab).mp ⟨ha,hb⟩ with ⟨h,k⟩|⟨h,k⟩ <;>
        simp [h,k,edgeProd,mul_comm]
    simp [hm,ha,hb]
  · intro q _ hne
    have hh : ¬ (a ∈ support2 e q ∧ b ∈ support2 e q) := by
      rintro ⟨h1,h2⟩
      apply hne
      rcases (support_pair e p a b hab).mp ⟨ha,hb⟩ with ⟨ha',hb'⟩|⟨ha',hb'⟩ <;>
        rw [ha'] at h1 <;> rw [hb'] at h2
      · exact (edge_unique e p q h1 h2).symm
      · exact (edge_unique e p q h2 h1).symm
    change (edgeProd f q : ℂ) * alt (mask (support2 e q)) (a,b) j = 0
    rw [edge_mask_zero e a b hh,mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

end Lift

namespace Lift
open Matrix
variable {m n d : ℕ}

theorem alt_star (W : Mat m n) : alt Wᴴ = (alt W)ᴴ := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [alt,Matrix.of_apply,Matrix.conjTranspose_apply,altEntry,pairEntry,Prod.swap,
    star_div₀,star_ofNat,star_sub,star_mul]
  ring

theorem alt_left_one (W : Mat m n) : alt 1 * alt W = alt W := by rw [alt_mul,one_mul]
theorem alt_right_one (W : Mat m n) : alt W * alt 1 = alt W := by rw [alt_mul,mul_one]

theorem edge_orth (e : Fin d ≃ Idx m n) (p q : Edges d) :
    alt (mask (support2 e p)) * alt (mask (support2 e q)) =
      if p=q then alt (mask (support2 e p)) else 0 := by
  rw [alt_mul]
  by_cases h : p=q
  · subst q; rw [mask_idem]; simp
  rw [ite_eq_right h]
  apply Matrix.ext
  rintro ⟨a,b⟩ j
  by_cases hab : a=b
  · subst b; simp [alt_zero_repeat]
  unfold mask
  rw [Matrix.diagonal_mul_diagonal,diag_alt_entry]
  have hn : ¬ (a ∈ support2 e p ∧ b ∈ support2 e p ∧ a ∈ support2 e q ∧ b ∈ support2 e q) := by
    rintro ⟨ha,hb,hc,hd⟩
    have he := (support_pair e p a b hab).mp ⟨ha,hb⟩
    rcases he with ⟨ha',hb'⟩|⟨ha',hb'⟩ <;> rw [ha'] at hc <;> rw [hb'] at hd
    · exact h (edge_unique e p q hc hd)
    · exact h (edge_unique e p q hd hc)
  by_cases h1 : a ∈ support2 e p <;> by_cases h2 : b ∈ support2 e p <;>
    by_cases h3 : a ∈ support2 e q <;> by_cases h4 : b ∈ support2 e q <;> simp [*] at *

def wedgeConj (U : Matrix.unitaryGroup (Idx m n) ℂ) (X : DMat m n) :=
  alt U.val * X * (alt U.val)ᴴ

theorem wedgeConj_alt (U : Matrix.unitaryGroup (Idx m n) ℂ) (X : Mat m n) :
    wedgeConj U (alt X) = alt (orbit X U) := by
  unfold wedgeConj orbit
  rw [← alt_star, alt_mul, alt_mul]
  rfl

theorem wedgeConj_mul (U : Matrix.unitaryGroup (Idx m n) ℂ) (X Y : Mat m n) :
    wedgeConj U (alt X) * wedgeConj U (alt Y) = wedgeConj U (alt X * alt Y) := by
  have hu : U.valᴴ*U.val=1 := U.property.1
  unfold wedgeConj
  rw [← alt_star]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (alt U.valᴴ) (alt U.val),alt_mul,hu]
  rw [← Matrix.mul_assoc (alt 1) (alt Y),alt_left_one]

theorem wedgeConj_sum {ι : Type} [Fintype ι] (U : Matrix.unitaryGroup (Idx m n) ℂ)
    (X : ι → DMat m n) : wedgeConj U (∑ i, X i) = ∑ i, wedgeConj U (X i) := by
  simp only [wedgeConj,Finset.mul_sum,Finset.sum_mul]

theorem wedgeConj_trace (U : Matrix.unitaryGroup (Idx m n) ℂ) (X : Mat m n) :
    (wedgeConj U (alt X)).trace = (alt X).trace := by
  have hu : U.valᴴ*U.val=1 := U.property.1
  unfold wedgeConj
  rw [Matrix.trace_mul_cycle, ← alt_star, alt_mul, hu,alt_left_one]

def edgeP (U : Matrix.unitaryGroup (Idx m n) ℂ) (e : Fin d ≃ Idx m n) (p : Edges d) :=
  wedgeConj U (alt (mask (support2 e p)))

theorem edgeP_prod (U : Matrix.unitaryGroup (Idx m n) ℂ) (e : Fin d ≃ Idx m n) (p q : Edges d) :
    edgeP U e p * edgeP U e q = if p=q then edgeP U e p else 0 := by
  unfold edgeP
  rw [wedgeConj_mul,edge_orth]
  by_cases h : p=q <;> simp [h,wedgeConj]

theorem edgeP_herm (U : Matrix.unitaryGroup (Idx m n) ℂ) (e : Fin d ≃ Idx m n) (p : Edges d) :
    (edgeP U e p).IsHermitian :=
  by
    have h := alt_herm (show (mask (support2 e p)).IsHermitian from mask_star _)
    unfold edgeP wedgeConj Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,h.eq,Matrix.mul_assoc]

theorem edgeP_trace (U : Matrix.unitaryGroup (Idx m n) ℂ) (e : Fin d ≃ Idx m n) (p : Edges d) :
    (edgeP U e p).trace = 1 := by
  unfold edgeP
  rw [wedgeConj_trace]
  have h := alt_trace (mask (support2 e p))
  have hm : (mask (support2 e p) : Mat m n).trace = 2 := by
    unfold mask
    rw [Matrix.trace_diagonal,Finset.sum_boole]
    have he : Finset.univ.filter (fun i => i ∈ support2 e p) = support2 e p := by ext i; simp
    rw [he]
    simp [support2,supp_ne e p]
  rw [mask_idem,hm] at h
  linear_combination h/2

theorem edgeP_diag (U : Matrix.unitaryGroup (Idx m n) ℂ) (e : Fin d ≃ Idx m n) (f : Fin d → ℝ) :
    alt (orbit (indexedD e f) U) = liftDiag (edgeP U e) (edgeProd f) := by
  rw [← wedgeConj_alt,edge_diag]
  unfold liftDiag
  rw [wedgeConj_sum]
  unfold edgeP wedgeConj
  simp

theorem edgeP_sum (U : Matrix.unitaryGroup (Idx m n) ℂ) (e : Fin d ≃ Idx m n) :
    ∑ p, edgeP U e p = alt (1 : Mat m n) := by
  have hi : indexedD e (fun _ => 1) = 1 := by simp [indexedD,Matrix.diagonal_one]
  have he := edgeP_diag U e (fun _ => 1)
  have hu : orbit (1 : Mat m n) U = 1 := by unfold orbit; rw [mul_one]; exact U.property.2
  simpa [hi,hu,liftDiag,edgeProd] using he.symm

theorem edgeP_unit (U : Matrix.unitaryGroup (Idx m n) ℂ) (e : Fin d ≃ Idx m n) (p : Edges d) :
    edgeP U e p * alt 1 = edgeP U e p := by
  rw [← edgeP_sum U e]
  simp [Finset.mul_sum,edgeP_prod]

#print axioms edgeP_trace
#print axioms edgeP_sum
end Lift

namespace Lift
open Matrix
variable {m n d : ℕ}

structure Lead (f : Fin d → ℝ) where
  i : Fin d
  j : Fin d
  k : Fin d
  l : Fin d
  hi : i.val = 0
  hj : j.val = 1
  hk : k.val = 2
  hl : l.val + 1 = d
  hdim : 3 < d
  mono : Antitone f
  pos : 0 < f k
  neg : f l < 0
  big : 3/2 ≤ f i + f j + f k

variable {f : Fin d → ℝ}

def Lead.S (L : Lead f) := f L.i + f L.j + f L.k
def Lead.Z (L : Lead f) := f L.i * f L.j + f L.i * f L.k + f L.j * f L.k
def Lead.F (L : Lead f) := f L.i^2 + f L.j^2 + f L.k^2

theorem Lead.top (L : Lead f) (a : Fin d) : f a ≤ f L.i :=
  L.mono (Fin.le_def.mpr (by rw [L.hi];omega))

theorem Lead.bottom (L : Lead f) (a : Fin d) : f L.l ≤ f a :=
  L.mono (Fin.le_def.mpr (by have := L.hl;omega))

theorem Lead.top2 (L : Lead f) (a b : Fin d) (h : a ≠ b) : f a + f b ≤ f L.i + f L.j := by
  have H : ∀ u : Fin d, u ≠ L.i → f u ≤ f L.j := by
    intro u hu
    apply L.mono
    have := L.hi; have := L.hj
    omega
  by_cases ha : a=L.i
  · subst a; exact add_le_add (le_refl _) (H _ h.symm)
  · linarith [H a ha,L.top b]

theorem Lead.top3 (L : Lead f) {a b c : Fin d} (h : a ≠ b) (h' : a ≠ c) (h'' : b ≠ c) :
    f a + f b + f c ≤ L.S := by
  unfold S
  have hk := L.hk
  by_cases ha : L.k ≤ a
  · linarith [L.mono ha,L.top2 b c h'']
  by_cases hb : L.k ≤ b
  · linarith [L.mono hb,L.top2 a c h']
  have hc : L.k ≤ c := by omega
  exact add_le_add (L.top2 a b h) (L.mono hc)

theorem Lead.ipos (L : Lead f) : 0 < f L.i := L.pos.trans_le (L.top _)
theorem Lead.jpos (L : Lead f) : 0 < f L.j :=
  L.pos.trans_le (L.mono (by have := L.hj;have := L.hk;omega))

theorem Lead.pair_neg (L : Lead f) (p : Edges d) (hp : edgeProd f p < 0) :
    0 < f p.val.1 ∧ f p.val.2 < 0 := by
  have h := L.mono p.property.le
  rcases mul_neg_iff.mp hp with h'|h'
  · exact h'
  · exfalso; linarith [h'.1,h'.2]

theorem Lead.excludes (L : Lead f) {u : Fin d} (h : f u < 0) :
    u ≠ L.i ∧ u ≠ L.j ∧ u ≠ L.k := by
  exact ⟨fun he => (not_lt_of_ge L.ipos.le) (he ▸ h),fun he => (not_lt_of_ge L.jpos.le) (he ▸ h),
    fun he => (not_lt_of_ge L.pos.le) (he ▸ h)⟩

theorem Lead.mass (L : Lead f) (s : Finset (Fin d)) (hs : ∀ i ∈ s, f i < 0) :
    L.F + ∑ i ∈ s, f i ^ 2 ≤ ∑ i, f i ^ 2 := by
  have hi := L.hi;have hj := L.hj;have hk := L.hk
  have hi' : L.i ∉ s := fun h => (L.excludes (hs _ h)).1 rfl
  have hj' : L.j ∉ s := fun h => (L.excludes (hs _ h)).2.1 rfl
  have hk' : L.k ∉ s := fun h => (L.excludes (hs _ h)).2.2 rfl
  have hij : L.i ≠ L.j := by omega
  have hik : L.i ≠ L.k := by omega
  have hjk : L.j ≠ L.k := by omega
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => f i ^ 2)
    (Finset.subset_univ (insert L.i (insert L.j (insert L.k s)))) (fun i _ _ => sq_nonneg _)
  simpa [F,hi',hj',hk',hij,hik,hjk,add_assoc] using h

def Lead.threshold (L : Lead f) (δ : ℝ) := L.Z + L.S*f L.l ≤ Real.sqrt 3 * δ

def Lead.doublePD (L : Lead f) := Real.sqrt 3 < L.S^2/2 + (Real.sqrt 3-1/2)*L.F -
    ((f L.i+f L.j)^2+f L.i^2)/(4*Real.sqrt 3)
def Lead.triplePD (L : Lead f) := Real.sqrt 3 < L.S^2/2 + (Real.sqrt 3-1/2)*L.F -
    3*f L.i^2/(4*Real.sqrt 3)

theorem Lead.two_impossible (L : Lead f) (h2 : L.doublePD) {δ : ℝ} (hd : δ = 1-∑ i, f i^2)
    {p q r : Edges d} (hp : edgeProd f p < 0) (hr : edgeProd f r < 0)
    (hpq : p ≠ q) (h : p.val.2=q.val.2) (h' : p.val.2 ≠ r.val.2)
    (ht : L.Z + (edgeProd f p + edgeProd f q + edgeProd f r) ≤ Real.sqrt 3*δ) : False := by
  have hn := (L.pair_neg p hp).2
  have hm := (L.pair_neg r hr).2
  have ha := L.mass {p.val.2,r.val.2} (by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption)
  rw [Finset.sum_pair h'] at ha
  have he : p.val.1 ≠ q.val.1 := fun ne => hpq (Subtype.ext (Prod.ext ne h))
  have a1 := mul_le_mul_of_nonpos_right (L.top2 _ _ he) hn.le
  have a2 := mul_le_mul_of_nonpos_right (L.top r.val.1) hm.le
  have a3 := yu_column_penalty (f L.i+f L.j) (-f p.val.2)
  have a4 := yu_column_penalty (f L.i) (-f r.val.2)
  have a5 := mul_le_mul_of_nonneg_left (show δ ≤ 1-L.F-(f p.val.2^2+f r.val.2^2) by linarith)
    (Real.sqrt_nonneg 3)
  unfold doublePD S at h2
  rw [add_div] at h2
  unfold Z edgeProd at ht
  rw [← h] at ht
  unfold F at a5 h2
  linarith only [a1,a2,a3,a4,a5,ht,h2]

theorem Lead.three_impossible (L : Lead f) (h3 : L.triplePD) {δ : ℝ} (hd : δ = 1-∑ i, f i^2)
    {p q r : Edges d} (hp : edgeProd f p < 0) (hq : edgeProd f q < 0) (hr : edgeProd f r < 0)
    (h : p.val.2 ≠ q.val.2) (h' : p.val.2 ≠ r.val.2) (h'' : q.val.2 ≠ r.val.2)
    (ht : L.Z + (edgeProd f p + edgeProd f q + edgeProd f r) ≤ Real.sqrt 3*δ) : False := by
  have hn := (L.pair_neg p hp).2
  have ho := (L.pair_neg q hq).2
  have hm := (L.pair_neg r hr).2
  have ha := L.mass {p.val.2,q.val.2,r.val.2} (by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption)
  simp [h,h',h''] at ha
  have a1 := mul_le_mul_of_nonpos_right (L.top p.val.1) hn.le
  have a2 := mul_le_mul_of_nonpos_right (L.top q.val.1) ho.le
  have a3 := mul_le_mul_of_nonpos_right (L.top r.val.1) hm.le
  have a4 := yu_column_penalty (f L.i) (-f p.val.2)
  have a5 := yu_column_penalty (f L.i) (-f q.val.2)
  have a6 := yu_column_penalty (f L.i) (-f r.val.2)
  have a7 := mul_le_mul_of_nonneg_left
    (show δ ≤ 1-L.F-(f p.val.2^2+f q.val.2^2+f r.val.2^2) by linarith) (Real.sqrt_nonneg 3)
  unfold triplePD S at h3
  rw [mul_div_assoc] at h3
  unfold Z edgeProd at ht
  unfold F at a7 h3
  linarith only [a1,a2,a3,a4,a5,a6,a7,ht,h3]

end Lift

namespace Lift
variable {d : ℕ} {f : Fin d → ℝ}

theorem Lead.negative_columns (L : Lead f) (h2 : L.doublePD) (h3 : L.triplePD)
    {δ : ℝ} (hd : δ = 1-∑ i, f i^2)
    {p q r : Edges d} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : edgeProd f p < 0) (hq : edgeProd f q < 0) (hr : edgeProd f r < 0)
    (ht : L.Z + (edgeProd f p + edgeProd f q + edgeProd f r) ≤ Real.sqrt 3*δ) :
    L.threshold δ := by
  by_cases a : p.val.2=q.val.2
  · by_cases b : p.val.2=r.val.2
    · have h1 : p.val.1 ≠ q.val.1 := fun h => hpq (Subtype.ext (Prod.ext h a))
      have h2' : p.val.1 ≠ r.val.1 := fun h => hpr (Subtype.ext (Prod.ext h b))
      have h3' : q.val.1 ≠ r.val.1 := fun h => hqr (Subtype.ext (Prod.ext h (a.symm.trans b)))
      have ha := L.top3 h1 h2' h3'
      have hb := (L.pair_neg p hp).2
      have hc := mul_le_mul_of_nonpos_right ha hb.le
      have hS : 0 ≤ L.S := by unfold S; linarith [L.big]
      have hd' := mul_le_mul_of_nonneg_left (L.bottom p.val.2) hS
      unfold edgeProd at ht
      rw [← a,← b] at ht
      unfold threshold
      linarith
    · exact (L.two_impossible h2 hd hp hr hpq a b ht).elim
  by_cases b : p.val.2=r.val.2
  · exact (L.two_impossible h2 hd hp hq hpr b a (by linarith)).elim
  by_cases c : q.val.2=r.val.2
  · exact (L.two_impossible h2 hd hq hp hqr c (Ne.symm a) (by linarith)).elim
  exact (L.three_impossible h3 hd hp hq hr a b c ht).elim

theorem three_min {ι : Type} [Fintype ι] (a : ι → ℝ) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : a i < 0) (hj : a j < 0) (hk : a k < 0) :
    ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ a p ≤ a r ∧ a q ≤ a r ∧ a r < 0 ∧
      ∀ u, u ≠ p → u ≠ q → a r ≤ a u := by
  classical
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ a ⟨i, Finset.mem_univ _⟩
  have hne : (Finset.univ.erase p).Nonempty := by
    by_cases h : i=p
    · exact ⟨j,Finset.mem_erase.mpr ⟨h ▸ hij.symm, Finset.mem_univ _⟩⟩
    · exact ⟨i,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩
  obtain ⟨q,hq,hq'⟩ := Finset.exists_min_image _ a hne
  have hqp := (Finset.mem_erase.mp hq).1
  have hne' : ∃ t ∈ (Finset.univ.erase p).erase q, a t < 0 := by
    by_cases h1 : i=p ∨ i=q
    · by_cases h2 : j=p ∨ j=q
      · have h3 : k ≠ q ∧ k ≠ p := by grind
        exact ⟨k,by simp [h3.1,h3.2],hk⟩
      · exact ⟨j,by simp [(not_or.mp h2).1,(not_or.mp h2).2],hj⟩
    · exact ⟨i,by simp [(not_or.mp h1).1,(not_or.mp h1).2],hi⟩
  obtain ⟨t,ht,ht'⟩ := hne'
  obtain ⟨r,hr,hr'⟩ := Finset.exists_min_image _ a ⟨t,ht⟩
  obtain ⟨hrq,hrp⟩ := Finset.mem_erase.mp hr
  exact ⟨p,q,r,hqp.symm,(Finset.mem_erase.mp hrp).1.symm,hrq.symm,
    hp r (Finset.mem_univ _),hq' r hrp,lt_of_le_of_lt (hr' t ht) ht',
    fun u hup huq => hr' u (by simp [hup,huq])⟩

def mark3 {ι : Type} [DecidableEq ι] (i j k t : ι) : ℝ := if t ∈ ({i,j,k} : Finset ι) then 1 else 0

theorem marked3 {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ t, mark3 i j k t) = 3 ∧ (∑ t, mark3 i j k t * f t) = f i+f j+f k := by
  have he : ∀ g : ι → ℝ, (∑ t, mark3 i j k t * g t) = g i+g j+g k := by
    intro g
    unfold mark3
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
    simp [hij,hik,hjk,add_assoc]
  exact ⟨by have ht := he (fun _ => 1); norm_num at ht; exact ht, he f⟩

theorem Lead.spectral_outer (L : Lead f) (h2 : L.doublePD) (h3 : L.triplePD)
    {δ : ℝ} (hd : δ = 1-∑ i, f i^2) (hd0 : 0 ≤ δ)
    {B : Edges d → Edges d → ℝ} (hb : ∀ i j, 0 ≤ B i j)
    (hs : ∀ i j, B i j = B j i) (hr : ∀ i, ∑ j, B i j = 1)
    (hM : transport B (fun i j => (edgeProd f i + edgeProd f j)^2) ≤ 2*δ^2) :
    L.threshold δ := by
  have hi := L.hi;have hj := L.hj;have hk := L.hk;have hl := L.hl;have hdim := L.hdim
  let a : Edges d := ⟨(L.i,L.l),by simp; omega⟩
  let b : Edges d := ⟨(L.j,L.l),by simp; omega⟩
  let c : Edges d := ⟨(L.k,L.l),by simp; omega⟩
  let u : Edges d := ⟨(L.i,L.j),by simp; omega⟩
  let v : Edges d := ⟨(L.i,L.k),by simp; omega⟩
  let w : Edges d := ⟨(L.j,L.k),by simp; omega⟩
  have ha : edgeProd f a < 0 := mul_neg_of_pos_of_neg L.ipos L.neg
  have hb' : edgeProd f b < 0 := mul_neg_of_pos_of_neg L.jpos L.neg
  have hc : edgeProd f c < 0 := mul_neg_of_pos_of_neg L.pos L.neg
  have H : ∀ x y : Edges d, x.val.1 ≠ y.val.1 ∨ x.val.2 ≠ y.val.2 → x ≠ y := by
    rintro x y h rfl; simp at h
  obtain ⟨p,q,r,hpq,hpr,hqr,hp,hq,hneg,hrest⟩ := three_min (edgeProd f)
    (H a b (Or.inl (by change L.i ≠ L.j;omega))) (H a c (Or.inl (by change L.i ≠ L.k;omega)))
    (H b c (Or.inl (by change L.j ≠ L.k;omega))) ha hb' hc
  obtain ⟨hm1,hm2⟩ := marked3 (edgeProd f)
    (H u v (Or.inr (by change L.j ≠ L.k;omega))) (H u w (Or.inl (by change L.i ≠ L.j;omega)))
    (H v w (Or.inl (by change L.i ≠ L.j;omega)))
  obtain ⟨hn1,hn2⟩ := marked3 (edgeProd f) hpq hpr hqr
  have hm : ∀ z, edgeProd f z < 0 → mark3 u v w z = 0 := by
    intro z hz
    have hu : 0 < edgeProd f u := mul_pos L.ipos L.jpos
    have hv : 0 < edgeProd f v := mul_pos L.ipos L.pos
    have hw : 0 < edgeProd f w := mul_pos L.jpos L.pos
    have h1 : z ≠ u := fun h => (by rw [h] at hz; linarith)
    have h2' : z ≠ v := fun h => (by rw [h] at hz; linarith)
    have h3' : z ≠ w := fun h => (by rw [h] at hz; linarith)
    simp [mark3,h1,h2',h3']
  have houter := reverse_product hb hs hr
    (show ∀ z, mark3 u v w z = 0 ∨ mark3 u v w z = 1 from fun z => by unfold mark3; split <;> simp)
    hm1 hn1 (neg_nonneg.mpr hneg.le) hd0 (ξ := edgeProd f) (by
      intro z
      rw [neg_neg]
      by_cases h : z ∈ ({p,q,r} : Finset _)
      · have hle : edgeProd f z ≤ edgeProd f r := by
          simp only [Finset.mem_insert,Finset.mem_singleton] at h
          rcases h with rfl|rfl|rfl <;> first | assumption | exact le_rfl
        exact Or.inr ⟨by simp only [mark3,h,↓reduceIte],hle,hm z (hle.trans_lt hneg)⟩
      · have hzp : z ≠ p := fun he => h (by simp [he])
        have hzq : z ≠ q := fun he => h (by simp [he])
        exact Or.inl ⟨by simp only [mark3,h,↓reduceIte],hrest z hzp hzq⟩) hM
  simp only [add_mul,Finset.sum_add_distrib,hm2,hn2] at houter
  exact L.negative_columns h2 h3 hd hpq hpr hqr (hp.trans_lt hneg) (hq.trans_lt hneg) hneg houter

#print axioms Lead.spectral_outer
end Lift

namespace Lift
open Matrix
variable {m n d : ℕ} {f : Fin d → ℝ}

theorem indexed_trace (e : Fin d ≃ Idx m n) (f : Fin d → ℝ) :
    (indexedD e f).trace = ((∑ i, f i : ℝ) : ℂ) := by
  unfold indexedD
  rw [Matrix.trace_diagonal,← Equiv.sum_comp e,Complex.ofReal_sum]
  simp

theorem indexed_mul (e : Fin d ≃ Idx m n) (f g : Fin d → ℝ) :
    indexedD e f * indexedD e g = indexedD e (fun i => f i * g i) := by
  simp only [indexedD,Matrix.diagonal_mul_diagonal,Complex.ofReal_mul]

theorem indexed_herm (e : Fin d ≃ Idx m n) (f : Fin d → ℝ) : (indexedD e f).IsHermitian := by
  unfold indexedD Matrix.IsHermitian
  rw [Matrix.diagonal_conjTranspose]
  apply congrArg diagonal
  funext i
  simp

theorem edge_sum (e : Fin d ≃ Idx m n) (f : Fin d → ℝ) :
    2*(∑ p, edgeProd f p) = (∑ i, f i)^2 - ∑ i, f i^2 := by
  let U : Matrix.unitaryGroup (Idx m n) ℂ := 1
  have h1 : orbit (indexedD e f) U = indexedD e f := by simp [orbit,U]
  have h2 := edgeP_diag U e f
  rw [h1] at h2
  have ht : (alt (indexedD e f)).trace = ((∑ p, edgeProd f p : ℝ) : ℂ) := by
    rw [h2]
    simp only [liftDiag, Matrix.trace_sum, Matrix.trace_smul, edgeP_trace,
      smul_eq_mul,mul_one, Complex.ofReal_sum]
  have h := alt_trace (indexedD e f)
  rw [ht,indexed_mul,indexed_trace,indexed_trace] at h
  apply Complex.ofReal_injective
  push_cast
  simpa only [sq,Complex.ofReal_sum,Complex.ofReal_mul] using h

def Lead.sel (L : Lead f) : Finset (Fin d) := {L.i,L.j,L.k,L.l}
def Lead.ind (L : Lead f) (i : Fin d) : ℝ := if i ∈ L.sel then 1 else 0

theorem Lead.sum_sel (L : Lead f) (g : Fin d → ℝ) :
    ∑ i ∈ L.sel, g i = g L.i + g L.j + g L.k + g L.l := by
  have hi := L.hi;have hj := L.hj;have hk := L.hk;have hl := L.hl;have hd := L.hdim
  have h1 : L.i ≠ L.j := by omega
  have h2 : L.i ≠ L.k := by omega
  have h3 : L.i ≠ L.l := by omega
  have h4 : L.j ≠ L.k := by omega
  have h5 : L.j ≠ L.l := by omega
  have h6 : L.k ≠ L.l := by omega
  simp [sel,h1,h2,h3,h4,h5,h6,add_assoc]

theorem Lead.sum_ind (L : Lead f) : ∑ i, L.ind i = 4 := by
  have h := L.sum_sel (fun _ => 1)
  unfold ind
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,h]
  norm_num

theorem Lead.edge_sel (L : Lead f) (e : Fin d ≃ Idx m n) :
    (∑ p, edgeProd L.ind p) = 6 ∧
    (∑ p, edgeProd L.ind p * edgeProd f p) = L.Z + L.S*f L.l := by
  have h := edge_sum e L.ind
  have h1 : ∀ i, L.ind i ^2 = L.ind i := by intro i; unfold ind;split <;> norm_num
  simp only [h1,L.sum_ind] at h
  refine ⟨by linarith, ?_⟩
  have hh := edge_sum e (fun i => L.ind i * f i)
  have h2 : ∀ p, edgeProd (fun i => L.ind i*f i) p = edgeProd L.ind p * edgeProd f p :=
    fun p => by unfold edgeProd;ring
  have h3 : ∀ g : Fin d → ℝ, ∑ i, L.ind i*g i = g L.i+g L.j+g L.k+g L.l := by
    intro g
    simp only [ind,ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter,L.sum_sel]
  simp only [h2,mul_pow,h1,h3] at hh
  unfold Z S
  linarith

def Lead.shift (L : Lead f) := 1/2 + f L.l
def Lead.variance (L : Lead f) := L.F-L.S^2/3
def Lead.tail (L : Lead f) := (∑ i, f i^2) - L.F - f L.l^2

theorem Lead.var_bound (L : Lead f) : 0 ≤ L.variance ∧
    (f L.i-L.S/3)^2 ≤ 2/3*L.variance ∧ (f L.k-L.S/3)^2 ≤ 2/3*L.variance := by
  unfold variance F S
  refine ⟨?_,?_,?_⟩ <;> linarith [sq_nonneg (f L.i-f L.j),sq_nonneg (f L.i-f L.k),sq_nonneg (f L.j-f L.k)]

theorem Lead.tail_bound (L : Lead f) : 0 ≤ L.tail ∧ ∀ i ∉ L.sel, f i^2 ≤ L.tail := by
  have ha : ∑ i ∈ L.selᶜ, f i ^ 2 = L.tail := by
    have h := Finset.sum_add_sum_compl L.sel (fun i => f i^2)
    rw [L.sum_sel] at h
    unfold tail F
    linarith
  rw [← ha]
  exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, fun i hi =>
    Finset.single_le_sum (f := fun j => f j^2) (fun _ _ => sq_nonneg _) (Finset.mem_compl.mpr hi)⟩

theorem Lead.identities (L : Lead f) {δ : ℝ} (hd : δ = 1-∑ i, f i^2) :
    δ = L.shift-L.shift^2-(L.S-3/2)-(L.S-3/2)^2/3-L.variance-L.tail ∧
    L.Z+L.S*f L.l = 3*L.shift/2+(1/2+L.shift)*(L.S-3/2)+(L.S-3/2)^2/3-L.variance/2 := by
  unfold shift tail variance F S Z
  rw [hd]
  constructor <;> ring

theorem Lead.entry_bounds (L : Lead f) {δ : ℝ} (hd : δ = 1-∑ i, f i^2)
    (hd0 : 0 ≤ δ) (hthr : L.threshold δ) :
    let d := L.shift
    let B := d*(27/200-d)
    let c := 1/2 - Real.sqrt (2/3*(141/100)*B)
    0 ≤ d ∧ d ≤ 27/200 ∧ 434/1000 ≤ c ∧ c ≤ f L.k ∧ f L.i ≤ 57/100 ∧
      L.tail ≤ B ∧ 0 ≤ B ∧ Real.sqrt B ≤ 68/1000 := by
  obtain ⟨h1,h2⟩ := L.identities hd
  have hbig : 3/2 ≤ L.S := L.big
  obtain ⟨ha,hb,_,_,he,hv,hτ,_,_⟩ := yu_budget (sub_nonneg.mpr hbig)
    L.var_bound.1 L.tail_bound.1 hd0 h1 h2 hthr
  let B := L.shift*(27/200-L.shift)
  have hb0 : 0 ≤ B := L.tail_bound.1.trans he
  have hb1 : B ≤ (27/400)^2 := by unfold B; nlinarith [sq_nonneg (L.shift-27/400)]
  have hv0 : 0 ≤ 2/3*(141/100)*B := by positivity
  have hc : Real.sqrt (2/3*(141/100)*B) ≤ 66/1000 := by
    nlinarith [Real.sq_sqrt hv0]
  have hh : Real.sqrt B ≤ 68/1000 := by nlinarith [Real.sq_sqrt hb0]
  have hi := L.var_bound.2.1
  have hk := L.var_bound.2.2
  have hi' : f L.i-L.S/3 ≤ Real.sqrt (2/3*(141/100)*B) := Real.le_sqrt_of_sq_le (by unfold B; linarith)
  have hk' : L.S/3-f L.k ≤ Real.sqrt (2/3*(141/100)*B) := Real.le_sqrt_of_sq_le (by unfold B;linarith)
  change L.S-3/2 ≤ B at hτ
  exact ⟨ha,hb,by linarith,by linarith,by linarith,he,hb0,hh⟩

#print axioms Lead.entry_bounds
end Lift

namespace Lift
open Matrix
variable {m n d : ℕ} {f : Fin d → ℝ}

theorem Lead.ind_cases (L : Lead f) (p : Edges d) :
    (edgeProd L.ind p = 0 ∧ (p.val.1 ∉ L.sel ∨ p.val.2 ∉ L.sel)) ∨
    (edgeProd L.ind p = 1 ∧ p.val.1 ∈ L.sel ∧ p.val.2 ∈ L.sel) := by
  by_cases h : p.val.1 ∈ L.sel <;> by_cases k : p.val.2 ∈ L.sel <;> simp [edgeProd,ind,h,k]

theorem Lead.edge_bounds (L : Lead f) {δ : ℝ} (hd : δ = 1-∑ i, f i^2)
    (hd0 : 0 ≤ δ) (hthr : L.threshold δ) :
    let d := L.shift
    let B := d*(27/200-d)
    let c := 1/2 - Real.sqrt (2/3*(141/100)*B)
    let g := c * min c (1/2-d)
    let h := 57/100 * Real.sqrt B
    15/100 ≤ g ∧ 0 ≤ h ∧ h ≤ 57/100*(68/1000) ∧
      (∀ p, edgeProd L.ind p = 1 → g ≤ |edgeProd f p|) ∧
      (∀ p, edgeProd L.ind p = 0 → |edgeProd f p| ≤ h) ∧
      (∀ p, edgeProd f p ≤ (57/100)^2) := by
  obtain ⟨hd1,hd2,hc,hck,ha,he,hb0,hb⟩ := L.entry_bounds hd hd0 hthr
  let B := L.shift*(27/200-L.shift)
  let c := 1/2 - Real.sqrt (2/3*(141/100)*B)
  have hcc : 434/1000 ≤ c := hc
  have hcf : c ≤ f L.k := hck
  have hmin : 365/1000 ≤ min c (1/2-L.shift) := le_min (by linarith) (by linarith)
  have hu : ∀ i, |f i| ≤ 57/100 := by
    intro i
    have h := L.bottom i
    have h1 := L.top i
    unfold shift at hd1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hl : ∀ i, i ∈ L.sel → i ≠ L.l → c ≤ |f i| := by
    intro i hi hne
    have hi0 := L.hi;have hj0 := L.hj;have hk0 := L.hk
    have hit : i ≤ L.k := by
      simp only [sel,Finset.mem_insert,Finset.mem_singleton] at hi
      omega
    exact (hcf.trans (L.mono hit)).trans (le_abs_self _)
  have hm : ∀ i, i ∈ L.sel → min c (1/2-L.shift) ≤ |f i| := by
    intro i hi
    by_cases h : i=L.l
    · subst i; apply le_trans (min_le_right _ _); unfold shift; linarith [neg_le_abs (f L.l)]
    · exact (min_le_left _ _).trans (hl _ hi h)
  have ho : ∀ i, i ∉ L.sel → |f i| ≤ Real.sqrt B := by
    intro i hi
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (L.tail_bound.2 i hi).trans he
  refine ⟨?_,by positivity, mul_le_mul_of_nonneg_left hb (by norm_num),?_,?_,?_⟩
  · have hm' := mul_le_mul hcc hmin (by norm_num) (show 0 ≤ c by linarith)
    change 15/100 ≤ c*min c (1/2-L.shift)
    linarith
  · intro p hp
    obtain ⟨h1,h2⟩ := ((L.ind_cases p).resolve_left (fun h => by linarith [h.1])).2
    have hn : p.val.1 ≠ L.l := by
      intro h
      have ht := p.property
      have hll := L.hl
      omega
    rw [edgeProd,abs_mul]
    exact mul_le_mul (hl _ h1 hn) (hm _ h2) (le_trans (by norm_num) hmin) (abs_nonneg _)
  · intro p hp
    have ht := ((L.ind_cases p).resolve_right (fun h => by linarith [h.1])).2
    rw [edgeProd,abs_mul]
    rcases ht with h|h
    · rw [mul_comm]; exact mul_le_mul (hu _) (ho _ h) (abs_nonneg _) (by norm_num)
    · exact mul_le_mul (hu _) (ho _ h) (abs_nonneg _) (by norm_num)
  · intro p
    refine le_trans (le_abs_self _) ?_
    rw [edgeProd,abs_mul,sq]
    exact mul_le_mul (hu _) (hu _) (abs_nonneg _) (by norm_num)

theorem Lead.make_transport (L : Lead f) (e : Fin d ≃ Idx m n)
    (U : Matrix.unitaryGroup (Idx m n) ℂ) (W : Mat m n) (hW : W = orbit (indexedD e f) U)
    (hd : deficit W = 1-∑ i, f i^2) (hd0 : 0 ≤ deficit W) (hthr : L.threshold (deficit W)) :
    ∃ k : ℕ, Nonempty (SpectralTransport W L.S k) := by
  let j := (Fintype.equivFin (Edges d)).symm
  let E := orbit (indexedD e L.ind) U
  have h1 : E.IsHermitian := by
    unfold E orbit Matrix.IsHermitian
    simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      (indexed_herm e L.ind).eq,Matrix.mul_assoc]
  have h2 : E*E=E := by
    have hu : star U.val * U.val = 1 := U.property.1
    have hi : ∀ i, L.ind i * L.ind i = L.ind i := by intro i; unfold ind;split <;> norm_num
    unfold E orbit
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U.val) U.val,hu,Matrix.one_mul,
      ← Matrix.mul_assoc (indexedD e L.ind) (indexedD e L.ind),indexed_mul]
    simp only [hi]
  have h3 : E.trace=4 := by
    have hu : star U.val * U.val = 1 := U.property.1
    unfold E orbit
    rw [Matrix.trace_mul_cycle,hu,Matrix.one_mul,indexed_trace,L.sum_ind];norm_num
  have h4 : ∀ g : Fin d → ℝ, alt (orbit (indexedD e g) U) =
      liftDiag (edgeP U e ∘ j) (edgeProd g ∘ j) := by
    intro g
    rw [edgeP_diag]
    exact (Equiv.sum_comp j (fun p => (edgeProd g p : ℂ) • edgeP U e p)).symm
  obtain ⟨h6,hr⟩ := L.edge_sel e
  have hs : (∑ i, edgeProd L.ind (j i)*edgeProd f (j i)) = L.Z+L.S*f L.l :=
    (Equiv.sum_comp j (fun p => edgeProd L.ind p * edgeProd f p)).trans hr
  obtain ⟨hg,hh,hh2,hin,hout,hu⟩ := L.edge_bounds hd hd0 hthr
  let B := L.shift*(27/200-L.shift)
  let c := 1/2 - Real.sqrt (2/3*(141/100)*B)
  refine ⟨Fintype.card (Edges d),⟨{
    E := E, herm := h1, idem := h2, tr := h3
    P := edgeP U e ∘ j, hp := fun i => edgeP_herm U e (j i)
    prod := ?_, trP := fun i => edgeP_trace U e (j i)
    sumP := (Equiv.sum_comp j (edgeP U e)).trans (edgeP_sum U e)
    unitP := fun i => edgeP_unit U e (j i)
    ξ := edgeProd f ∘ j, w := edgeProd L.ind ∘ j, hW := ?_, hE := h4 L.ind
    hw := ?_, h6 := (Equiv.sum_comp j (edgeProd L.ind)).trans h6
    d := L.shift, v := L.variance, e := L.tail, hv := L.var_bound.1, he := L.tail_bound.1
    hid := (L.identities hd).1, hr := hs.trans (L.identities hd).2, hu := hs.le.trans hthr
    g := c*min c (1/2-L.shift), h := 57/100 * Real.sqrt B
    hg := hg, hg1 := le_rfl, hh := hh, hh1 := le_rfl, hh2 := by linarith
    hin := fun i => hin (j i), hout := fun i => hout (j i), hin1 := fun i _ => hu (j i)
    hout1 := ?_ }⟩⟩
  · intro i l
    simp only [Function.comp_apply,edgeP_prod,j.apply_eq_iff_eq]
  · exact (congrArg alt hW).trans (h4 f)
  · intro i
    exact (L.ind_cases (j i)).imp And.left And.left
  · intro i hi
    have h := (abs_le.mp ((hout (j i) hi).trans hh2)).1
    rw [neg_mul]
    exact h

#print axioms Lead.make_transport
end Lift

namespace Lift
open Matrix
variable {m n d : ℕ} {f : Fin d → ℝ}

theorem lead_extract (hd : 3 < d) (hf : Antitone f) (ht : ∑ i, f i = 1)
    (hh : ∑ i, f i^2 ≤ 1) (hs : 3/2 ≤ ∑ i, if i.val < 3 then f i else 0) :
    ∃ L : Lead f, (∑ i, if i.val < 3 then f i else 0) = L.S := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let k : Fin d := ⟨2,by omega⟩
  let l : Fin d := ⟨d-1,by omega⟩
  have hi : i.val = 0 := rfl
  have hj : j.val = 1 := rfl
  have hk : k.val = 2 := rfl
  have hl : l.val+1=d := by unfold l; simp;omega
  have hij : i ≠ j := by omega
  have hik : i ≠ k := by omega
  have hjk : j ≠ k := by omega
  have htop : (∑ i, if i.val < 3 then f i else 0) = f i+f j+f k := by
    have h : (Finset.univ.filter (fun i : Fin d => i.val < 3)) = {i,j,k} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      omega
    rw [← Finset.sum_filter,h]
    simp [hij,hik,hjk,add_assoc]
  rw [htop] at hs
  have hp : 0 < f k := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => f i ^ 2)
      (Finset.subset_univ ({i,j} : Finset _)) (fun i _ _ => sq_nonneg _)
    rw [Finset.sum_pair hij] at h
    by_contra! hn
    nlinarith [sq_nonneg (f i-f j)]
  have hn : f l < 0 := by
    by_contra! hn
    have hlt : ∀ t : Fin d, 0 ≤ f t := fun t => hn.trans (hf (by omega))
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f)
      (Finset.subset_univ ({i,j,k} : Finset _)) (fun i _ _ => hlt i)
    simp [hij,hik,hjk,ht] at h
    linarith
  exact ⟨⟨i,j,k,l,hi,hj,hk,hl,hd,hf,hp,hn,hs⟩,htop⟩

theorem spectral_input {W : Mat m n} (hw : Witness W) :
    let f := hw.1.1.eigenvalues₀
    let e : Fin (Fintype.card (Idx m n)) ≃ Idx m n := Fintype.equivOfCardEq (Fintype.card_fin _)
    W = orbit (indexedD e f) hw.1.1.eigenvectorUnitary ∧
      deficit W = 1-∑ i, f i^2 ∧ ∑ i, f i = 1 := by
  let e : Fin (Fintype.card (Idx m n)) ≃ Idx m n := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine ⟨hw.1.1.spectral_theorem,?_,?_⟩
  · unfold deficit
    rw [hs_eigenvalues hw.1.1]
    exact congrArg (fun r : ℝ => 1-r) (Equiv.sum_comp e.symm (fun i => hw.1.1.eigenvalues₀ i ^ 2))
  · have ht := congrArg Complex.re (hw.1.1.trace_eq_sum_eigenvalues.symm.trans hw.2)
    have hs : ∑ i, hw.1.1.eigenvalues i = 1 := by simpa [Complex.re_sum] using ht
    exact (Equiv.sum_comp e.symm hw.1.1.eigenvalues₀).symm.trans hs

theorem transport_extract {W : Mat m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hw : Witness W) (hs : 3/2 ≤ kyFan3 W hw.1.1)
    (h2 : ∀ a b c : ℝ, 3/2 ≤ a+b+c → Real.sqrt 3 < (a+b+c)^2/2 +
      (Real.sqrt 3-1/2)*(a^2+b^2+c^2) - ((a+b)^2+a^2)/(4*Real.sqrt 3))
    (h3 : ∀ a b c : ℝ, 3/2 ≤ a+b+c → Real.sqrt 3 < (a+b+c)^2/2 +
      (Real.sqrt 3-1/2)*(a^2+b^2+c^2) - (3*a^2)/(4*Real.sqrt 3))
    (hM : (omegaMat W * omegaMat W).trace.re ≤ 2*deficit W^2) :
    ∃ k, Nonempty (SpectralTransport W (kyFan3 W hw.1.1) k) := by
  have hd : 3 < Fintype.card (Idx m n) := by simp [Idx]; nlinarith
  obtain ⟨hW,hdef,ht⟩ := spectral_input hw
  have h0 := deficit_nonneg hw
  have hh : ∑ i, hw.1.1.eigenvalues₀ i ^2 ≤ 1 := by linarith
  obtain ⟨L,hL⟩ := lead_extract hd hw.1.1.eigenvalues₀_antitone ht hh hs
  let e : Fin (Fintype.card (Idx m n)) ≃ Idx m n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let U := hw.1.1.eigenvectorUnitary
  let P := edgeP U e
  have he := edgeP_prod U e
  have hr := coupling_row P (edgeP_sum U e) (edgeP_trace U e) (edgeP_unit U e)
  have hb := coupling_pos P (edgeP_herm U e) (fun i => by simpa using he i i)
  have hdiag := (congrArg alt hW).trans (edgeP_diag U e hw.1.1.eigenvalues₀)
  rw [coupling_omega P _ (edgeP_trace U e) he hr W hdiag] at hM
  have hs' := L.spectral_outer (h2 _ _ _ L.big) (h3 _ _ _ L.big) hdef h0 hb (coupling_symm P) hr hM
  change kyFan3 W hw.1.1 = L.S at hL
  rw [hL]
  exact L.make_transport e U W hW hdef h0 hs'

#print axioms transport_extract
end Lift

theorem bp_to_moment_data_of_omega {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {W : Mat m n}
    (hw : Witness W) (hs : 3/2 ≤ kyFan3 W hw.1.1)
    (h2 : ∀ a b c : ℝ, 3/2 ≤ a+b+c → Real.sqrt 3 < (a+b+c)^2/2 +
      (Real.sqrt 3-1/2)*(a^2+b^2+c^2) - ((a+b)^2+a^2)/(4*Real.sqrt 3))
    (h3 : ∀ a b c : ℝ, 3/2 ≤ a+b+c → Real.sqrt 3 < (a+b+c)^2/2 +
      (Real.sqrt 3-1/2)*(a^2+b^2+c^2) - (3*a^2)/(4*Real.sqrt 3))
    (hM : (Lift.omegaMat W * Lift.omegaMat W).trace.re ≤ 2*deficit W^2) :
    ∃ k : ℕ, Nonempty (MomentData (kyFan3 W hw.1.1) (deficit W) (Fin k)) :=
  bp_to_moment_data_of_transport hm hn hw hs (fun _ => hM)
    (fun _ => Lift.transport_extract hm hn hw hs h2 h3 hM)

#print axioms bp_to_moment_data_of_omega

namespace Lift
open Matrix Fourth
variable {m n : ℕ}

def regroup (m n : ℕ) : Quad m n ≃ ((Idx n n × Idx n n) × (Idx m m × Idx m m)) where
  toFun := fun ⟨⟨⟨i,a⟩,⟨k,b⟩⟩,⟨⟨j,c⟩,⟨l,d⟩⟩⟩ => (((a,b),(c,d)),((i,k),(j,l)))
  invFun := fun ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨i,k⟩,⟨j,l⟩⟩⟩ => (((i,a),(k,b)),((j,c),(l,d)))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def regroupB (m n : ℕ) := (regroup m n).trans (Equiv.prodComm _ _)

def sumEnergy (W : Mat m n) : ℂ := ∑ p, ∑ q, ∑ i, ∑ j, energy (symCoeff W p q i j)

theorem split_plus (W : Mat m n) (u : Quad m n) :
    let v := regroup m n u
    symCoeff W v.1.1 v.1.2 v.2.1 v.2.2 =
      2*(omegaMat W u.1 u.2 + omegaMat W (swapA u.1) u.2) := by
  rcases u with ⟨⟨⟨i,a⟩,⟨k,b⟩⟩,⟨⟨j,c⟩,⟨l,d⟩⟩⟩
  simp only [regroup,Equiv.coe_fn_mk,symCoeff,coeff,Prod.swap,omegaMat,Matrix.add_apply,
    reflectA, Matrix.submatrix_apply,swapA,alt,Matrix.of_apply,altEntry,pairEntry]
  ring

theorem split_minus (W : Mat m n) (u : Quad m n) :
    let v := regroupB m n u
    symCoeff (swapSides W) v.1.1 v.1.2 v.2.1 v.2.2 =
      2*(omegaMat W u.1 u.2 - omegaMat W (swapA u.1) u.2) := by
  rcases u with ⟨⟨⟨i,a⟩,⟨k,b⟩⟩,⟨⟨j,c⟩,⟨l,d⟩⟩⟩
  simp only [regroupB,regroup,Equiv.coe_fn_mk,Equiv.trans_apply,Equiv.prodComm_apply,
    symCoeff,coeff,Prod.swap,omegaMat,Matrix.add_apply,swapSides,
    reflectA,Matrix.submatrix_apply,swapA,alt,Matrix.of_apply,altEntry,pairEntry]
  ring

theorem regroup_energy {α : Type} [Fintype α] (W : Mat m n)
    (e : α ≃ ((Idx n n × Idx n n) × (Idx m m × Idx m m))) :
    sumEnergy W = ∑ i : α, energy (symCoeff W (e i).1.1 (e i).1.2 (e i).2.1 (e i).2.2) := by
  let f := fun p : ((Idx n n × Idx n n) × (Idx m m × Idx m m)) =>
    energy (symCoeff W p.1.1 p.1.2 p.2.1 p.2.2)
  have h : ∑ i, f (e i) = ∑ i, f i := Equiv.sum_comp e f
  change sumEnergy W = ∑ i, f (e i)
  rw [h]
  simp only [sumEnergy,f,Fintype.sum_prod_type]

theorem quad_energy (W : Mat m n) (hw : W.IsHermitian) :
    (omegaMat W * omegaMat W).trace = ∑ u : Quad m n, energy (omegaMat W u.1 u.2) := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,energy,(omega_herm hw).apply]

theorem sum_energy_identity (W : Mat m n) (hw : W.IsHermitian) :
    sumEnergy W + sumEnergy (swapSides W) = 16 * (omegaMat W * omegaMat W).trace := by
  rw [regroup_energy W (regroup m n),regroup_energy (swapSides W) (regroupB m n),
    quad_energy W hw,← Finset.sum_add_distrib]
  have h : ∀ u : Quad m n,
      energy (symCoeff W ((regroup m n) u).1.1 ((regroup m n) u).1.2
        ((regroup m n) u).2.1 ((regroup m n) u).2.2) +
      energy (symCoeff (swapSides W) ((regroupB m n) u).1.1 ((regroupB m n) u).1.2
        ((regroupB m n) u).2.1 ((regroupB m n) u).2.2) =
      8 * (energy (omegaMat W u.1 u.2) + energy (omegaMat W (swapA u.1) u.2)) := by
    intro u
    rw [split_plus,split_minus]
    simp only [energy,star_mul,star_ofNat,star_add,star_sub]
    ring
  have he : (∑ u : Quad m n, energy (omegaMat W (swapA u.1) u.2)) =
      ∑ u : Quad m n, energy (omegaMat W u.1 u.2) :=
    Equiv.sum_comp (Equiv.prodCongr (swapEquiv m n) (Equiv.refl _))
      (fun u : Quad m n => energy (omegaMat W u.1 u.2))
  simp only [h,← Finset.mul_sum,Finset.sum_add_distrib,he]
  ring

theorem omega_bound {W : Mat m n} (hw : Witness W) :
    (omegaMat W * omegaMat W).trace.re ≤ 2*deficit W^2 := by
  have h1 : (sumEnergy W).re ≤ 16*deficit W^2 := sym_bound hw
  have h2 : (sumEnergy (swapSides W)).re ≤ 16*deficit (swapSides W)^2 := sym_bound (swapSides_witness hw)
  have he : deficit (swapSides W) = deficit W := by
    rw [← defectA_trace (swapSides_witness hw)]
    exact defectB_trace hw
  rw [he] at h2
  have h3 := congrArg Complex.re (sum_energy_identity W hw.1.1)
  norm_num [Complex.mul_re] at h3
  linarith

#print axioms omega_bound
end Lift

theorem bp_to_moment_data {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {W : Mat m n}
    (hw : Witness W) (hs : 3/2 ≤ kyFan3 W hw.1.1)
    (h2 : ∀ a b c : ℝ, 3/2 ≤ a+b+c → Real.sqrt 3 < (a+b+c)^2/2 +
      (Real.sqrt 3-1/2)*(a^2+b^2+c^2) - ((a+b)^2+a^2)/(4*Real.sqrt 3))
    (h3 : ∀ a b c : ℝ, 3/2 ≤ a+b+c → Real.sqrt 3 < (a+b+c)^2/2 +
      (Real.sqrt 3-1/2)*(a^2+b^2+c^2) - (3*a^2)/(4*Real.sqrt 3)) :
    ∃ k : ℕ, Nonempty (MomentData (kyFan3 W hw.1.1) (deficit W) (Fin k)) :=
  bp_to_moment_data_of_omega hm hn hw hs h2 h3 (Lift.omega_bound hw)

#print axioms bp_to_moment_data
end RankThreeEndpoint
