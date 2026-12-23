import BGG.CategoryO.TranslationDominantPair
import BGG.Verma.FiniteHighestWeightSummand
import BGG.Enveloping.EquivariantContraction

/-! Two tests for central projection. Homogeneous highest vectors
already lie in the required summand. A nonzero image in that summand
detects a nonzero projected morphism. -/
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


omit [IsAlgClosed K] in
theorem projected_nonzero (y : Wt) {X Y : O} (f : X ⟶ Y) (u : X.obj)
    (hu : f.hom.hom u ∈ Center.centralCharacterSpace (χ y)) (hn : f.hom.hom u ≠ 0) :
    (projection H Δ (χ y)).map f ≠ 0 := by
  intro he
  let z := CentralProjectionExact.projection H Δ X.property (χ y) u
  have hz := DFunLike.congr_fun (congrArg (fun a => a.hom.hom) he) z
  have h := CentralProjectionExact.naturality H Δ X.property Y.property f.hom.hom (χ y) u
  rw [CentralProjectionExact.projection_mem H Δ Y.property hu] at h
  exact hn (congrArg Subtype.val (h.symm.trans hz))

variable
  {E : Type u} [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E] [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
  [Module.Finite K E]

theorem top_in_tensor (t x : Wt) (w : W) (a : Wt)
    (ha : a + dot w.val t = dot w.val x)
    (z : E) (hz : z ≠ 0) (hv : HW a z) :
    let X := V t w
    let Y := (tensorObj H Δ E (((incl) t).obj X))
    let u : Y.obj := z ⊗ₜ[K] (show X.obj from Verma.generator H Δ (dot w.val t))
    u ∈ Center.centralCharacterSpace (χ x) ∧ u ≠ 0 := by
  let X := V t w
  let Y := tensorObj H Δ E (((incl) t).obj X)
  let v : X.obj := Verma.generator H Δ (dot w.val t)
  have hne : v ≠ 0 := Verma.generator_ne_zero H Δ _
  have hV : HW (dot w.val t) v :=
    ⟨HighestWeightQuotient.positive_generator H (nPos H Δ) _,HighestWeightQuotient.cartan_generator H (nPos H Δ) _⟩
  obtain ⟨hn,hh⟩ := Verma.tensor_highestWeight H Δ hz hne hv hV
  rw [ha] at hh
  let g : Verma.Space H Δ (dot w.val x) →ₗ[U] E ⊗[K] X.obj :=
    HighestWeightQuotient.lift H (nPos H Δ) _ hh
  let g' : (V x w).obj →ₗ[U] Y.obj := g
  refine ⟨?_,hn⟩
  have he : g' (Verma.generator H Δ (dot w.val x)) = (z ⊗ₜ[K] v : E ⊗[K] X.obj) :=
    HighestWeightQuotient.lift_generator H (nPos H Δ) _ hh
  have hp := CentralProjectionHom.mem_component H Δ (χ x) (V x w)
    (Verma.generator H Δ (dot w.val x))
  have h := CentralProjectionExact.preserves g' (χ x) _ hp
  exact he ▸ h

end BGG.TranslationComposition
