import BGG.Examples.Sl2.ExplicitForm
import BGG.Examples.Sl2.RootVerma
import BGG.Verma.HighestWeightContravariance
import BGG.CategoryO.Simple

/-! Normalized explicit contravariant forms on every simple sl2 highest-weight module. -/
set_option Elab.async false
noncomputable section
namespace BGG.Sl2
open Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "H" => diagonalSubalgebra
set_option maxHeartbeats 1150000
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
local notation "R" => rootSystem H
local notation "Δ" => standardBase
local notation "U" => Verma.U
local notation "w" => diagonalWeight

open BGG.Sl2.Verma
variable (z : ℂ)
local notation "Z" => w z
local notation "V" => BGG.Verma.Space H Δ (Z)
local notation "N" => BGG.Verma.maximalSubmodule H Δ (Z)
local notation "Lz" => BGG.Verma.SimpleQuotient H Δ (Z)
local notation "g" => BGG.Verma.generator H Δ (Z)

def transportedForm : ContravariantForm (M := V) matrixTranspose where
  bilin := (explicitForm z).compl₁₂ ((vermaComparison z).restrictScalars ℂ).toLinearMap
    ((vermaComparison z).restrictScalars ℂ).toLinearMap
  symmetric := fun x y => explicitForm_symm z (vermaComparison z x) (vermaComparison z y)
  contravariant := BGG.Verma.contravariant_pullback H Δ (Z) matrixTranspose
    (vermaComparison z).toLinearMap (explicitForm z) (explicitContravariant z).contravariant

theorem transported_top : (transportedForm z).bilin (g) (g) = 1 := by
  change explicitForm z (vermaComparison z (g)) (vermaComparison z (g)) = 1
  rw [vermaComparison_generator,explicitForm_top]

theorem transported_radical : (transportedForm z).contravariant.radical = (N) :=
  BGG.Verma.normalized_contravariant_radical_eq_maximalSubmodule H Δ (Z) matrixTranspose
    transpose_diagonal (transportedForm z) (transported_top z)

def explicitSimpleForm : ContravariantForm (M := Lz) matrixTranspose :=
  (transportedForm z).quotient (N) (transported_radical z).ge

theorem explicitSimpleForm_nondegenerate : (explicitSimpleForm z).bilin.Nondegenerate :=
  ((transportedForm z).quotient_nondegenerate_iff (N) (transported_radical z).ge).mpr
    (transported_radical z).symm

def simpleMonomial (n : ℕ) : Lz := (N).mkQ ((vermaComparison z).symm (monomial z n))

theorem simpleMonomial_zero : simpleMonomial z 0 = BGG.Verma.simpleGenerator H Δ (Z) := by
  rw [simpleMonomial,monomial_zero,← vermaComparison_generator z,LinearEquiv.symm_apply_apply]
  rfl

theorem simpleMonomial_succ (n : ℕ) :
    simpleMonomial z (n+1) = ι f • simpleMonomial z n := by
  rw [simpleMonomial,← f_monomial,map_smul,map_smul]
  rfl

/-- The diagonal formula remains true on the actual simple quotient, also
at a natural highest weight where the tail consists of zero vectors. -/
theorem simple_pairing (i j : ℕ) :
    (explicitSimpleForm z).bilin (simpleMonomial z i) (simpleMonomial z j) =
      if i = j then ∏ k ∈ Finset.range i, ((k:ℂ)+1)*(z-k) else 0 := by
  change explicitForm z (vermaComparison z ((vermaComparison z).symm (monomial z i)))
    (vermaComparison z ((vermaComparison z).symm (monomial z j))) = _
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact explicitForm_monomial z i j

theorem simple_top :
    (explicitSimpleForm z).bilin (BGG.Verma.simpleGenerator H Δ (Z))
      (BGG.Verma.simpleGenerator H Δ (Z)) = 1 :=
  transported_top z

end BGG.Sl2
