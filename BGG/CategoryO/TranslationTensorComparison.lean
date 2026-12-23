import BGG.CategoryO.TranslationDominantPair
import BGG.Enveloping.EquivariantContraction

/-! A natural transformation from two tensor-projection steps to one.
The intermediate central summand is included before contraction. -/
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

variable (t x y : H →ₗ[K] K)
  {F : Type u} [AddCommGroup F] [Module K F] [Module (UniversalEnvelopingAlgebra K L) F]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) F] [SMulCommClass (UniversalEnvelopingAlgebra K L) K F]
  {E : Type u} [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E] [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
  {D : Type u} [AddCommGroup D] [Module K D] [Module (UniversalEnvelopingAlgebra K L) D]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) D] [SMulCommClass (UniversalEnvelopingAlgebra K L) K D]
  [Module.Finite K F] [Module.Finite K E] [Module.Finite K D]
local notation "T₁" => between H Δ E (χ t) (χ x)
local notation "T₂" => between H Δ F (χ x) (χ y)
local notation "T₃" => between H Δ D (χ t) (χ y)
local notation "A₁" => centralCategoryToO H Δ (χ t) ⋙ tensorFunctor H Δ E
local notation "A₂" => (T₁) ⋙ centralCategoryToO H Δ (χ x) ⋙ tensorFunctor H Δ F
local notation "A₃" => centralCategoryToO H Δ (χ t) ⋙ tensorFunctor H Δ D


def firstInclusion (X : (C) t) : ((T₁).obj X).obj →ₗ[U] E ⊗[K] X.obj :=
  (Center.centralCharacterSpace (M:=((A₁).obj X).obj) (χ x)).subtype

theorem firstInclusion_map {X Y : (C) t} (g : X ⟶ Y) (z : ((T₁).obj X).obj) :
    firstInclusion H Δ t x Y (((T₁).map g).hom.hom z) =
      tensorEnvelopingMap (LinearMap.id (M:=E)) g.hom.hom (firstInclusion H Δ t x X z) := rfl

variable (p : Pair K L F E D)

def contractMap (X : (C) t) : (A₂).obj X ⟶ (A₃).obj X :=
  ObjectProperty.homMk (ModuleCat.ofHom (contract p (firstInclusion H Δ t x X)))

theorem contractMap_natural {X Y : (C) t} (f : X ⟶ Y) :
    (A₂).map f ≫ contractMap H Δ t x p Y = contractMap H Δ t x p X ≫ (A₃).map f := by
  apply ObjectProperty.hom_ext;apply ModuleCat.hom_ext;apply LinearMap.ext
  intro z
  exact (contract_natural p (firstInclusion H Δ t x X) (firstInclusion H Δ t x Y)
    f.hom.hom ((T₁).map f).hom.hom (firstInclusion_map H Δ t x f) z).symm

def contractNat : (A₂) ⟶ (A₃) where
  app X := contractMap H Δ t x p X
  naturality _ _ f := contractMap_natural H Δ t x p f

def comparison : (T₁) ⋙ (T₂) ⟶ (T₃) :=
  Functor.whiskerRight (contractNat H Δ t x p) (projection H Δ (χ y))

theorem comparison_apply (X : (C) t) :
    (comparison H Δ t x y p).app X = (projection H Δ (χ y)).map (contractMap H Δ t x p X) := rfl

end BGG.TranslationComposition
