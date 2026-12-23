import BGG.CategoryO.TranslationAdjunction
import BGG.CategoryO.CentralProjective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-! Native derived adjunction and preservation of projectivity under compatible translation. -/
noncomputable section
namespace BGG.TranslationHomological
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Module LieAlgebra.IsKilling
open BGG.Lie.RootTriangular BGG.CategoryO BGG.TranslationFunctors
open scoped TensorProduct ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 1600000

/-- Scalar multiplication commutes with restricting a morphism to its central summand. -/
instance projectionLinear (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) :
    Functor.Linear K (projection H Δ χ) where
  map_smul _ _ := rfl

/-- The block inclusion is K-linear on the actual morphisms. -/
instance inclusionLinear (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) :
    Functor.Linear K (centralCategoryToO H Δ χ) where
  map_smul _ _ := rfl

section Tensor
variable (E : Type u) [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E] [Module.Finite K E]
attribute [local instance] TranslationFunctors.tensorModule TranslationFunctors.tensorTower
  TranslationFunctors.tensorComm

/-- Tensoring by a finite factor is K-linear, with the canonical scalar restriction on bundled modules. -/
instance tensorLinear : Functor.Linear K (tensorFunctor H Δ E) where
  map_smul {X Y} f r := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    let d := (TranslationFunctors.tensorModule E Y.obj).toDistribMulAction
    letI : SMul (UniversalEnvelopingAlgebra K L) (E ⊗[K] Y.obj) := d.toDistribSMul.toSMul
    change tensorEnvelopingMap (LinearMap.id (M := E)) (r • f).hom.hom t = (algebraMap K (UniversalEnvelopingAlgebra K L) r) • tensorEnvelopingMap (LinearMap.id (M := E)) f.hom.hom t; induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add,map_add,hx,hy]
      exact (d.smul_add _ _ _).symm
    | tmul e x =>
      change (e ⊗ₜ[K] ((algebraMap K (UniversalEnvelopingAlgebra K L) r) • f.hom.hom x)) =
        (algebraMap K (UniversalEnvelopingAlgebra K L) r) • (e ⊗ₜ[K] f.hom.hom x)
      rw [algebraMap_smul,algebraMap_smul,TensorProduct.tmul_smul]

/-- The composite finite-tensor and block-projection functor is K-linear. -/
instance betweenLinear (χ ψ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) :
    Functor.Linear K (between H Δ E χ ψ) := by
  unfold between
  infer_instance
end Tensor

/-- Compatible translation inherits linearity of the tensor-projection composite. -/
instance translationLinear (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam)) :
    Functor.Linear K (translation H Δ lam mu h) := by
  unfold translation
  infer_instance

local instance translation_left (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam)) :
    (translation H Δ lam mu h).IsLeftAdjoint :=
  (TranslationAdjunction.adjunction H Δ lam mu h
    (TranslationAdjunction.reverseCompatible H Δ lam mu h)).isLeftAdjoint

local instance translation_right (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam)) :
    (translation H Δ lam mu h).IsRightAdjoint :=
  (TranslationAdjunction.adjunction H Δ mu lam
    (TranslationAdjunction.reverseCompatible H Δ lam mu h) h).isRightAdjoint

/-- Biadjointness supplies finite limits and colimits, hence additive translation. -/
instance translationAdditive (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam)) :
    (translation H Δ lam mu h).Additive := (translation H Δ lam mu h).additive_of_preserves_binary_products

local instance blockExt (lam : H →ₗ[K] K) :
    HasExt.{u} (CentralCategory H Δ (Center.centralCharacter H Δ lam)) :=
  hasExt_of_enoughProjectives.{u} (CentralCategory H Δ (Center.centralCharacter H Δ lam))

/-- Humphreys 7.2: the native K-linear Ext adjunction in every degree between the two actual blocks. -/
def translationExt (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
    (hr : Center.IntegralWeight H Δ (lam-mu))
    (X : CentralCategory H Δ (Center.centralCharacter H Δ lam))
    (Y : CentralCategory H Δ (Center.centralCharacter H Δ mu)) (n : ℕ) :
    Ext ((translation H Δ lam mu h).obj X) Y n ≃ₗ[K] Ext X ((translation H Δ mu lam hr).obj Y) n :=
  (TranslationAdjunction.adjunction H Δ lam mu h hr).extLinearEquiv K

/-- The native degree-zero equivalence sends a morphism to its ordinary translation adjoint. -/
theorem translationExt_mk₀ (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
    (hr : Center.IntegralWeight H Δ (lam-mu))
    (X : CentralCategory H Δ (Center.centralCharacter H Δ lam))
    (Y : CentralCategory H Δ (Center.centralCharacter H Δ mu))
    (f : (translation H Δ lam mu h).obj X ⟶ Y) :
    translationExt H Δ lam mu h hr X Y 0 (Ext.mk₀ f) =
      Ext.mk₀ ((TranslationAdjunction.adjunction H Δ lam mu h hr).homEquiv X Y f) :=
  (TranslationAdjunction.adjunction H Δ lam mu h hr).extEquiv_mk₀ f

/-- A translation between compatible blocks maps actual projectives to projectives. -/
theorem translation_projective (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
    (X : CentralCategory H Δ (Center.centralCharacter H Δ lam)) (hX : Projective X) :
    Projective ((translation H Δ lam mu h).obj X) :=
  (TranslationAdjunction.adjunction H Δ lam mu h
    (TranslationAdjunction.reverseCompatible H Δ lam mu h)).map_projective X hX
end BGG.TranslationHomological
