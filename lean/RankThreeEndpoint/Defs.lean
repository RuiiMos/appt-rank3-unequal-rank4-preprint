import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
open scoped BigOperators ComplexOrder
namespace RankThreeEndpoint

abbrev Idx (m n : ℕ) := Fin m × Fin n
abbrev Mat (m n : ℕ) := Matrix (Idx m n) (Idx m n) ℂ
abbrev Local (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

variable {m n : ℕ}

def prodVec (x : Fin m → ℂ) (y : Fin n → ℂ) : Idx m n → ℂ :=
  fun i => x i.1 * y i.2

def BlockPositive (W : Mat m n) : Prop :=
  W.IsHermitian ∧ ∀ (x : Fin m → ℂ) (y : Fin n → ℂ),
    0 ≤ star (prodVec x y) ⬝ᵥ W.mulVec (prodVec x y)

def Witness (W : Mat m n) : Prop := BlockPositive W ∧ W.trace = 1

def RankThree (Q : Mat m n) : Prop := Q.IsHermitian ∧ Q * Q = Q ∧ Q.trace = 3

def pt (X : Mat m n) : Mat m n := fun i j => X (i.1, j.2) (j.1, i.2)

def rho (Q : Mat m n) (t : ℝ) : Mat m n :=
  (((m : ℂ) * n - 3 * (t : ℂ))⁻¹) • (1 - (t : ℂ) • Q)

def orbit (X : Mat m n) (U : Matrix.unitaryGroup (Idx m n) ℂ) : Mat m n :=
  U.val * X * star U.val

def Density (A : Local m) : Prop := A.PosSemidef ∧ A.trace = 1

def Separable (X : Mat m n) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (a : Fin r → Local m) (b : Fin r → Local n),
    (∀ k, 0 ≤ p k ∧ Density (a k) ∧ Density (b k)) ∧ (∑ k, p k) = 1 ∧
    ∀ i j, X i j = ∑ k, (p k : ℂ) * (a k i.1 j.1 * b k i.2 j.2)

def AbsSep (X : Mat m n) : Prop :=
  ∀ U : Matrix.unitaryGroup (Idx m n) ℂ, Separable (orbit X U)

def AbsPPT (X : Mat m n) : Prop :=
  ∀ U : Matrix.unitaryGroup (Idx m n) ℂ, (pt (orbit X U)).PosSemidef

def kyFan3 (W : Mat m n) (hW : W.IsHermitian) : ℝ :=
  ∑ i : Fin (Fintype.card (Idx m n)), if i.val < 3 then hW.eigenvalues₀ i else 0

def deficit (W : Mat m n) : ℝ := 1 - (W * W).trace.re

def IsBellPT (W : Mat m n) : Prop :=
  ∃ (A : Matrix (Fin m) (Fin 2) ℂ) (B : Matrix (Fin n) (Fin 2) ℂ),
    A.conjTranspose * A = 1 ∧ B.conjTranspose * B = 1 ∧
    ∀ i j, W i j = (∑ k : Fin 2, ∑ l : Fin 2,
      A i.1 k * B i.2 l * star (A j.1 l) * star (B j.2 k)) / 2

end RankThreeEndpoint
