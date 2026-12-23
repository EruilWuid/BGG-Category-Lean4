import BGG.Examples.Sl2.Indecomposables
import BGG.CategoryO.Character

/-! Ordinary weights of the actual simple quotient in the rank-one tensor exercise of §3.6. -/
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
open BGG.Weight
local notation "dot" => Center.dotAction H Δ
local notation "s₁" => weylSimple H Δ simpleIndex
local notation "cc" => Center.centralCharacter H Δ
open CategoryTheory BGG.ProjectiveClassification
open scoped ModuleCat.Algebra
local notation "VM" => CategoryO.vermaObject H Δ
local notation "S" => NativeVermaExtensions.simpleObj H Δ
local notation "Pr" => ProjectiveClassification.P H Δ
local notation "DV" => HighestWeightDuality.dualVermaObj H Δ
  (Chevalley.rootAntiInvolution H Δ) (Chevalley.rootAntiInvolution_cartan H Δ)
variable (m : ℕ)
local notation "hiWt" => w (m : ℂ)
local notation "loWt" => w (-(m : ℂ)-2)
set_option backward.isDefEq.respectTransparency false
local notation "Lₘ" => BGG.Verma.SimpleQuotient H Δ (hiWt)
local notation "Eₘ" => Verma.FiniteSpace m

local instance finiteModule : Module U (Eₘ) := envelopingModule (Verma.finiteRepresentation m)
local instance finiteTower : IsScalarTower ℂ U (Eₘ) :=
  envelopingModule_isScalarTower (Verma.finiteRepresentation m)
local instance finiteComm : SMulCommClass U ℂ (Eₘ) :=
  (envelopingModule_smulCommClass (Verma.finiteRepresentation m)).symm

def finiteProjection : Verma.Delta (m : ℂ) →ₗ[U] Eₘ :=
  Induction.linearOfIota (L := Algebra) (Verma.projection m) (fun x z =>
    (Verma.projection_ι_smul m x z).trans
      (envelopingModule_ι_smul (Verma.finiteRepresentation m) x (Verma.projection m z)).symm)

/-- The finite coefficient model really is L(m) for the chosen Cartan and base. -/
def simpleFiniteEquiv : Lₘ ≃ₗ[U] Eₘ := by
  let a := vermaComparison (m:ℂ)
  let p := (finiteProjection m).comp a.toLinearMap
  have he : p.ker = (Submodule.orderIsoMapComap a).symm (Verma.integralKernel m) := by
    rw [Submodule.orderIsoMapComap_symm_apply]
    ext x
    rfl
  have hc : IsCoatom p.ker := by
    rw [he,OrderIso.isCoatom_iff]
    exact Verma.integralKernel_isCoatom m
  have hk := (BGG.Verma.existsUnique_maximal H Δ (hiWt)).unique
    (BGG.Verma.maximalSubmodule_isCoatom H Δ (hiWt)) hc
  exact (Submodule.quotEquivOfEq _ _ hk).trans
    (p.quotKerEquivOfSurjective ((Verma.projection_surjective m).comp a.surjective))

def stringWeight (j : Fin (m+1)) := w ((m:ℂ)-2*(j.val:ℂ))

theorem stringWeight_injective : Function.Injective (stringWeight m) := by
  intro i j he
  have h' := DFunLike.congr_fun he hInDiagonal
  rw [stringWeight,stringWeight,diagonalWeight_h,diagonalWeight_h] at h'
  exact Fin.ext (Verma.weight_injective m h')

theorem finite_weight (j : Fin (m+1)) (t : H) :
    Verma.ι (t : Algebra) • Pi.basisFun ℂ (Fin (m+1)) j =
      stringWeight m j t • Pi.basisFun ℂ (Fin (m+1)) j := by
  change (envelopingModule (Verma.finiteRepresentation m)).smul
    (Verma.ι (t : Algebra)) _ = _
  rw [envelopingModule_ι_smul]
  conv_lhs => rw [diagonal_eq_smul t,map_smul,Verma.finiteRepresentation_h]
  ext k
  by_cases hk : k = j
  · subst k
    simp [Verma.finiteCartan,stringWeight,diagonalWeight,Pi.basisFun_apply,mul_comm]
  · simp [Verma.finiteCartan,Pi.basisFun_apply,Pi.single_apply,hk]

theorem simple_character (η : H →ₗ[ℂ] ℂ) :
    formalCharacter H (Lₘ) η = if ∃ j, stringWeight m j = η then 1 else 0 := by
  have he : formalCharacter H (Lₘ) = formalCharacter H (Eₘ) :=
    formalCharacter_eq_of_equiv (simpleFiniteEquiv m)
  rw [he]
  let := lieRingModuleOfEnveloping (k := ℂ) (g := Algebra) (M := Eₘ)
  let := lieModuleOfEnveloping (k := ℂ) (g := Algebra) (M := Eₘ)
  change (weightCharacter (M := Eₘ) η : ℤ) = _
  rw [weightCharacter_eq_card_basis (Pi.basisFun ℂ (Fin (m+1))) (stringWeight m) (finite_weight m)]
  split_ifs with h
  · obtain ⟨i,hi⟩ := h
    have hc : Nat.card {j : Fin (m+1) // stringWeight m j = η} = 1 :=
      Nat.card_eq_one_iff_exists.mpr ⟨⟨i,hi⟩,fun j =>
        Subtype.ext (stringWeight_injective m (j.property.trans hi.symm))⟩
    rw [hc,Int.natCast_one]
  · let : IsEmpty {j : Fin (m+1) // stringWeight m j = η} :=
      ⟨fun j => h ⟨j.val,j.property⟩⟩
    simp

end BGG.Sl2
