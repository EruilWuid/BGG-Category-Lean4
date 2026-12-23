import BGG.CategoryO.TranslationDominantPair
import BGG.Verma.EquivariantTopPair
import BGG.Enveloping.EquivariantContraction

/-! A finite tensor component needed to compare a direct translation with
a two-step translation. A dominant shift supplies the component from
same-facet translation of finite simple modules. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationComposition
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationRootCosetProjective
open TranslationReverseVerma TranslationVermaFiltration TranslationCharacters
open TranslationWallRoundTrip Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "χ" => Center.centralCharacter H Δ
local notation "B₀" => RationalRootBaseTransport.base (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "dot" => Center.dotAction H Δ
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

open TranslationExercises
attribute [local instance] TranslationHomological.translation_left TranslationHomological.translation_right
local notation "C" => fun t => CentralCategory H Δ (Center.centralCharacter H Δ t)
local notation "incl" => fun t => centralCategoryToO H Δ (Center.centralCharacter H Δ t)
local notation "ch" => objCharacter H Δ
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
local notation "S" => TranslationIntegralEquivalence.orbitSimple H Δ
local notation "T" => TranslationFunctors.translation H Δ
local notation "compat" => Center.IntegralWeight H Δ
local notation "rev" => TranslationAdjunction.reverseCompatible H Δ
local notation "q" => rootCosetOf H

local notation "Φ" => rootSystem H
local notation "cr" => RootPairing.coroot (rootSystem H)
local notation "dom" => DominantIntegral H Δ
local notation "rep" => TranslationFunctors.representative H Δ
local notation "B" => Weight.RationalIntegralSubsystem.base H Δ
local notation "G" => generatorBasis H Δ

open EquivariantPair
open scoped TensorProduct
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
attribute [local instance] tensorEnvelopingModule tensorEnvelopingModule_isScalarTower tensorEnvelopingModule_smulCommClass
local notation "L₀" => Verma.SimpleQuotient H Δ
local notation "v₀" => Verma.simpleGenerator H Δ
local notation "HW" => HighestWeightQuotient.IsHighestWeight H (nPos H Δ)


theorem finite_pair (a b δ : Wt) (ha : dom a) (hb : dom b)
    (h : compat (b-a)) (he : δ = rep a b h) :
    ∃ p : Pair K L (L₀ δ) (L₀ a) (L₀ b), ∃ y,
      p.apply y (v₀ a) ≠ 0 ∧ HW b (p.apply y (v₀ a)) := by
  subst δ
  let F := L₀ (rep a b h)
  let : Module.Finite K F := Verma.simpleQuotient_finite_of_dominantIntegral H Δ _
    (representative_dominant H Δ a b h)
  let A₀ := centralSimple H Δ (χ a) a rfl
  let B₁ := centralSimple H Δ (χ b) b rfl
  let X := (tensorObj H Δ F (((incl) a).obj A₀))
  let Y := (T a b h).obj A₀
  obtain ⟨e⟩ := translated_dominant H Δ a b ha hb h
  let p : X.obj →ₗ[U] Y.obj := CentralProjectionExact.projection H Δ X.property (χ b)
  have hp : Function.Surjective p := fun y => ⟨y.val,
    CentralProjectionExact.projection_mem H Δ X.property («χ»:=((χ b):_ → K)) y.property⟩
  let i : F ⊗[K] L₀ a ≃ₗ[U] X.obj :=
    tensorEnvelopingEquiv (K:=K) (L:=L) (N:=L₀ a) (Q:=A₀.obj)
      (LinearEquiv.refl U F) (show L₀ a ≃ₗ[U] A₀.obj from LinearEquiv.refl _ _)
  let g : F ⊗[K] L₀ a →ₗ[U] L₀ b := e.hom.hom.hom.comp (p.comp i.toLinearMap)
  have hg : Function.Surjective g :=
    ((centralCategory_epi_iff_surjective H Δ _ e.hom).mp inferInstance).comp (hp.comp i.surjective)
  have hne : g ≠ 0 := by
    obtain ⟨x,hx⟩ := hg (v₀ b)
    intro hz
    rw [hz,LinearMap.zero_apply] at hx
    exact Verma.simpleGenerator_ne_zero H Δ b hx.symm
  exact ⟨ofTensor g,top_pair H Δ a b (ofTensor g) (tensor_nonzero g hne)⟩

theorem paired_difference (t x y : Wt)
    (htx : compat (x-t)) (hxy : compat (y-x)) (hty : compat (y-t))
    (w : W) (ha : dom (w • (x-t))) (hb : dom (w • (y-t))) :
    let a := rep t x htx
    let b := rep t y hty
    ∃ p : Pair K L (L₀ (rep x y hxy)) (L₀ a) (L₀ b), ∃ u,
      p.apply u (v₀ a) ≠ 0 ∧ HW b (p.apply u (v₀ a)) := by
  let a := rep t x htx
  let b := rep t y hty
  have da := representative_dominant H Δ t x htx
  have db := representative_dominant H Δ t y hty
  have hab : compat (b-a) := Center.integralWeight_sub H Δ
    (Center.integralWeight_of_dominantIntegral H Δ db)
    (Center.integralWeight_of_dominantIntegral H Δ da)
  apply finite_pair H Δ a b _ da db hab
  symm
  apply representative_conjugate H Δ x y a b hxy hab w
  rw [show a = _ from representative_at H Δ t x htx w ha,
    show b = _ from representative_at H Δ t y hty w hb,← smul_sub,sub_sub_sub_cancel_right]

end BGG.TranslationComposition
