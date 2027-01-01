import RankThreeEndpoint.MainTheorem
import RankThreeEndpoint.IntervalCert27
import RankThreeEndpoint.BellSharpness
import RankThreeEndpoint.SeparableDuality
import RankThreeEndpoint.MomentLift
import RankThreeEndpoint.BellRigidity

/-!
# RankThreeEndpoint

Unconditional, dimension-free Lean 4.36.0 formalization of:

1. **Sharp Top-Three Eigenvalue-Sum Bound (`kyFan3_le_three_halves`)**:
   For all finite `m, n ≥ 2` and every trace-one Hermitian complex block-positive
   operator `W` on `ℂ^m ⊗ ℂ^n`, `kyFan3 W hw.1.1 ≤ 3 / 2`.
2. **Bell-PT Equality Rigidity (`kyFan3_eq_three_halves_imp_bell_pt`)**:
   Equality `kyFan3 W hw.1.1 = 3 / 2` forces `W` to be locally isometrically
   equivalent to the subsystem transpose (`pt`) of a `2 × 2` maximally entangled
   Bell state (`IsBellPT W`).
3. **All-Dimension Rank-Three Equal-Spectral-Deficit Endpoint Equivalence
   (`rank_three_equal_deficit_absSep_iff_absPPT`)**:
   For all finite `m, n ≥ 2`, every rank-three orthogonal projector `Q` on
   `ℂ^m ⊗ ℂ^n`, and every `t ∈ [0, 1]`,
   `(AbsSep (rho Q t) ↔ AbsPPT (rho Q t)) ∧ (AbsPPT (rho Q t) ↔ t ≤ 2 / 3)`.
-/

noncomputable section
open scoped ComplexOrder
namespace RankThreeEndpoint

/-- Unconditional dimension-free sharp bound on the sum of the three largest
eigenvalues of a complex block-positive trace-one witness. -/
theorem kyFan3_le_three_halves {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {W : Mat m n} (hw : Witness W) :
    kyFan3 W hw.1.1 ≤ 3 / 2 :=
  (kyFan3_of_moment_data hw interval27
    (fun hs => bp_to_moment_data hm hn hw hs yu_pd_two yu_pd_three)).1

/-- Unconditional equality rigidity: attaining `kyFan3 W = 3 / 2` forces
`W` to be locally isometrically equivalent to a `2 × 2` Bell-PT witness. -/
theorem kyFan3_eq_three_halves_imp_bell_pt {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {W : Mat m n} (hw : Witness W) (h32 : kyFan3 W hw.1.1 = 3 / 2) :
    IsBellPT W :=
  bell_rigidity hm hn hw h32
    ((kyFan3_of_moment_data hw interval27
      (fun hs => bp_to_moment_data hm hn hw hs yu_pd_two yu_pd_three)).2 h32)

/-- Sharp attainment in every finite local dimension pair `m, n ≥ 2`. -/
theorem kyFan3_sharp_attainment {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ W Q : Mat m n, Witness W ∧ RankThree Q ∧
      (W * Q).trace = (3 : ℂ) / 2 ∧ (pt W).PosSemidef :=
  bell_sharpness hm hn

/-- Unconditional all-dimension equivalence between absolute separability and
absolute PPT for rank-three equal-spectral-deficit states `rho Q t`. -/
theorem rank_three_equal_deficit_absSep_iff_absPPT {m n : ℕ} {Q : Mat m n} {t : ℝ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hq : RankThree Q) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (AbsSep (rho Q t) ↔ AbsPPT (rho Q t)) ∧ (AbsPPT (rho Q t) ↔ t ≤ 2 / 3) :=
  abs_equivalences_of_duality_and_bound hm hn hq ht ht1
    (bell_sharpness hm hn)
    (fun _ hw => kyFan3_le_three_halves hm hn hw)
    (rho_separable_of_witness_nonneg hm hn ht ht1)

end RankThreeEndpoint
