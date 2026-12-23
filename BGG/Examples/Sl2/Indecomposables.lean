import BGG.Examples.Sl2.Linkage
import BGG.Examples.Sl2.IntegralLattice
import BGG.CategoryO.TwoWeightIndecomposables

/-! The five possibilities for indecomposables in a regular integral sl2 block (§3.12). -/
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

theorem linked_ne : loWt ≠ hiWt := by
  intro he
  have ht := DFunLike.congr_fun he hInDiagonal
  rw [diagonalWeight_h,diagonalWeight_h] at ht
  have hre := congrArg Complex.re ht
  norm_num at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem lower_integral : Center.IntegralWeight H Δ (loWt) := by
  intro i
  refine ⟨-(m : ℤ) - 2,?_⟩
  rw [h_simple,diagonalWeight_h]
  norm_num

theorem lower_simple : IsSimpleModule U (BGG.Verma.Space H Δ (loWt)) := by
  let := Verma.reflected_delta_isSimple m
  exact IsSimpleModule.congr (vermaComparison (-(m:ℂ)-2))

/-- The maximal submodule is exactly the reflected simple, by the
concrete rank-one kernel computation and the normalized comparison. -/
theorem upper_radical_atom : IsAtom (BGG.Verma.maximalSubmodule H Δ (hiWt)) := by
  let a := Submodule.orderIsoMapComap (vermaComparison (m : ℂ))
  have hc := (a.symm.isCoatom_iff _).mpr (Verma.integralKernel_isCoatom m)
  have he := (BGG.Verma.existsUnique_maximal H Δ (hiWt)).unique
    (BGG.Verma.maximalSubmodule_isCoatom H Δ (hiWt)) hc
  rw [he]
  exact (a.symm.isAtom_iff _).mpr (Verma.integralKernel_isAtom m)

theorem regular_pair : TwoWeight.Pair H Δ (hiWt) (loWt) where
  ne := linked_ne m
  integral := lower_integral m
  simple := lower_simple m
  fiber := by
    intro η
    rw [central_fiber,show -(-(m:ℂ)-2)-2 = (m:ℂ) by ring]

theorem regular_diagram :
    Nonempty (TwoWeight.Diagram (S (hiWt)) (S (loWt)) (VM (hiWt)) (Pr (loWt)) (DV (hiWt))) :=
  (regular_pair m).diagram H Δ (verma_projective_nat m) (upper_radical_atom m)

theorem lower_cover_self_dual :
    Nonempty ((CategoryODuality.chevalleyEquivalence H Δ).functor.obj
      (Opposite.op (Pr (loWt))) ≅ Pr (loWt)) :=
  (regular_pair m).large_self_dual H Δ

/-- Humphreys §3.12. No projectivity, flag or duality assumptions are
required of the input object. -/
theorem indecomposable_cases
    (X : CategoryO.{0,0,0} ℂ Algebra H (nPos H Δ))
    (hc : CategoryO.HasGeneralizedCentralCharacter (cc (hiWt)) X.obj)
    (hx : ModuleIndecomposable U X.obj) :
    Nonempty (X ≅ S (hiWt)) ∨ Nonempty (X ≅ S (loWt)) ∨
    Nonempty (X ≅ VM (hiWt)) ∨ Nonempty (X ≅ DV (hiWt)) ∨ Nonempty (X ≅ Pr (loWt)) :=
  (regular_pair m).indecomposable_cases H Δ X (verma_projective_nat m) (upper_radical_atom m) hc hx

end BGG.Sl2
