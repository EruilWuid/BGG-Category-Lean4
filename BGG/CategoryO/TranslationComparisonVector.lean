import BGG.CategoryO.TranslationTensorComparison
import BGG.CategoryO.TranslationProjectedVector
import BGG.CategoryO.TranslationFinitePair

/-! The comparison of tensor-projection functors is nonzero on the
specified Verma module whenever the two displacement weights of the
chosen label are dominant integral. -/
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


theorem comparison_nonzero (p : Pair K L F E D) (w : W)
    (a b : Wt) (ha : a + dot w.val t = dot w.val x)
    (hb : b + dot w.val t = dot w.val y) (z : E) (hz : z ≠ 0) (ha' : HW a z)
    (u : F) (hu : p.apply u z ≠ 0) (hb' : HW b (p.apply u z)) :
    (comparison H Δ t x y p).app (V t w) ≠ 0 := by
  let X := V t w
  let v : X.obj := Verma.generator H Δ (dot w.val t)
  have h₁ := top_in_tensor H Δ t x w a ha z hz ha'
  have h₂ := top_in_tensor H Δ t y w b hb (p.apply u z) hu hb'
  let t₀ : ((T₁).obj X).obj := ⟨z ⊗ₜ[K] v,h₁.1⟩
  let g := contractMap H Δ t x p X
  let ξ : ((A₂).obj X).obj := u ⊗ₜ[K] t₀
  let η : ((A₃).obj X).obj := p.apply u z ⊗ₜ[K] v
  have he : g.hom.hom ξ = η := contract_pure p (firstInclusion H Δ t x X) u t₀ z v rfl
  rw [comparison_apply]
  apply projected_nonzero H Δ y g ξ
  · rw [he];exact h₂.1
  · rw [he];exact h₂.2

omit [IsAlgClosed K] in
theorem difference_at (w : W) (a b : Wt) :
    w • (b-a) + dot w.val a = dot w.val b := by
  change w • (b-a) + (w • (a+ρ)-ρ) = w • (b+ρ) - ρ
  simp only [smul_add,smul_sub]
  abel

theorem comparison_exists (htx : compat (x-t)) (hxy : compat (y-x)) (hty : compat (y-t))
    (w : W) (ha : dom (w • (x-t))) (hb : dom (w • (y-t))) :
    ∃ a : (T t x htx) ⋙ (T x y hxy) ⟶ (T t y hty), a.app (V t w) ≠ 0 := by
  let δ := rep x y hxy
  let a := rep t x htx
  let b := rep t y hty
  let : Module.Finite K (L₀ δ) := Verma.simpleQuotient_finite_of_dominantIntegral H Δ _
    (representative_dominant H Δ x y hxy)
  let : Module.Finite K (L₀ a) := Verma.simpleQuotient_finite_of_dominantIntegral H Δ _
    (representative_dominant H Δ t x htx)
  let : Module.Finite K (L₀ b) := Verma.simpleQuotient_finite_of_dominantIntegral H Δ _
    (representative_dominant H Δ t y hty)
  have h₁ : a + dot w.val t = dot w.val x := by
    rw [show a = _ from representative_at H Δ t x htx w ha,difference_at]
  have h₂ : b + dot w.val t = dot w.val y := by
    rw [show b = _ from representative_at H Δ t y hty w hb,difference_at]
  obtain ⟨p,u,hu,hu'⟩ := paired_difference H Δ t x y htx hxy hty w ha hb
  exact ⟨comparison H Δ t x y p,comparison_nonzero H Δ t x y p w a b h₁ h₂ (v₀ a)
    (Verma.simpleGenerator_ne_zero H Δ a) (Verma.simpleGenerator_highest H Δ a) u hu hu'⟩

end BGG.TranslationComposition
