import BGG.CategoryO.Abelian
import BGG.CategoryO.RestrictedDualClosure
import BGG.Weight.RestrictedDualReflexive

noncomputable section
namespace BGG
open CategoryTheory Opposite
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (LieAlgebra.IsKilling.rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)

namespace CategoryODuality
local instance scalarModule (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) : Module K M :=
  Module.compHom M (algebraMap K (UniversalEnvelopingAlgebra K L))
local instance scalarTower (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) :
    IsScalarTower K (UniversalEnvelopingAlgebra K L) M :=
  IsScalarTower.of_compHom K (UniversalEnvelopingAlgebra K L) M
local instance scalarComm (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) :
    SMulCommClass (UniversalEnvelopingAlgebra K L) K M :=
  ⟨fun a c m => by
    change a • (algebraMap K (UniversalEnvelopingAlgebra K L) c • m) =
      algebraMap K (UniversalEnvelopingAlgebra K L) c • (a • m)
    rw [smul_smul, smul_smul, Algebra.commutes c a]⟩
local instance lieRingModule (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) : LieRingModule L M :=
  lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
local instance lieModule (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) : LieModule K L M :=
  lieModuleOfEnveloping (k := K) (g := L) (M := M)

/-- Canonical scalar restriction agrees with any compatible scalar action. -/
theorem scalarRestriction_eq {M : Type u} [AddCommGroup M] [i : Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] :
    Module.compHom M (algebraMap K (UniversalEnvelopingAlgebra K L)) = i := by
  apply Module.ext
  funext c m
  exact algebraMap_smul (UniversalEnvelopingAlgebra K L) c m

/-- Bundle membership without imposing a second scalar-action hypothesis. -/
theorem property_of_membership {M : Type u} [AddCommGroup M] [i : Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
    (N : LieSubalgebra K L) (hM : IsInCategoryO K L H N M) :
    categoryOProperty K L H N (ModuleCat.of (UniversalEnvelopingAlgebra K L) M) := by
  unfold categoryOProperty
  have e := scalarRestriction_eq (K := K) (L := L) (M := M)
  have transport (j : Module K M)
      (tj : letI := j; IsScalarTower K (UniversalEnvelopingAlgebra K L) M)
      (cj : letI := j; SMulCommClass (UniversalEnvelopingAlgebra K L) K M)
      (e : j = i) :
      (letI := j; letI := tj; letI := cj; IsInCategoryO K L H N M) := by
    cases e
    exact hM
  exact transport _ _ _ e

/-- The actual stable transpose restricted dual, bundled in category O. -/
def obj (M : CategoryO.{u,u,u} K L H (Lie.RootTriangular.nPos H Δ)) :
    CategoryO.{u,u,u} K L H (Lie.RootTriangular.nPos H Δ) := by
  letI := τ.dualLieRingModule (M := M.obj)
  letI := τ.dualLieModule (M := M.obj)
  let W := τ.weightDualSubmodule (M := M.obj) H (adjoint_weightSemisimple H)
  letI := τ.weightDualEnvelopingModule (M := M.obj) H (adjoint_weightSemisimple H)
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L W)
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L W)).symm
  refine ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) W, ?_⟩
  exact property_of_membership H _ (M.property.weightDual H Δ τ hτ)

/-- Pullback on functionals is an actual enveloping-linear morphism of O. -/
def map {M N : CategoryO.{u,u,u} K L H (Lie.RootTriangular.nPos H Δ)} (f : M ⟶ N) :
    obj H Δ τ hτ N ⟶ obj H Δ τ hτ M := by
  letI := τ.dualLieRingModule (M := M.obj)
  letI := τ.dualLieModule (M := M.obj)
  letI := τ.dualLieRingModule (M := N.obj)
  letI := τ.dualLieModule (M := N.obj)
  letI := τ.weightDualEnvelopingModule (M := M.obj) H (adjoint_weightSemisimple H)
  letI := τ.weightDualEnvelopingModule (M := N.obj) H (adjoint_weightSemisimple H)
  exact ObjectProperty.homMk (ModuleCat.ofHom
    (τ.weightDualEnvelopingMap H (adjoint_weightSemisimple H) (envelopingLinearMapToLie f.hom.hom)))

/-- Contravariant restricted duality on the existing full subcategory O. -/
def functor : (CategoryO.{u,u,u} K L H (Lie.RootTriangular.nPos H Δ))ᵒᵖ ⥤
    CategoryO.{u,u,u} K L H (Lie.RootTriangular.nPos H Δ) where
  obj M := obj H Δ τ hτ M.unop
  map f := map H Δ τ hτ f.unop
  map_id M := by rfl
  map_comp f g := by rfl

/-- Biduality, including its evaluation formula, with canonical scalar restriction. -/
def evalEquivData (M : CategoryO.{u,u,u} K L H (Lie.RootTriangular.nPos H Δ)) :
    {e : M.obj ≃ₗ[UniversalEnvelopingAlgebra K L] (obj H Δ τ hτ (obj H Δ τ hτ M)).obj //
      ∀ m φ, (e m).val φ = φ.val m} := by
  letI := τ.dualLieRingModule (M := M.obj)
  letI := τ.dualLieModule (M := M.obj)
  let W := τ.weightDualSubmodule (M := M.obj) H (adjoint_weightSemisimple H)
  letI := τ.weightDualEnvelopingModule (M := M.obj) H (adjoint_weightSemisimple H)
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L W)
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L W)).symm
  letI : ∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace M.obj χ) :=
    M.property.weightSpace_finite H Δ
  let origK : Module K W := inferInstance
  let origL : LieRingModule L W := inferInstance
  have buildLie (jL : LieRingModule L W) (jLM : letI := jL; LieModule K L W)
      (ej : jL = origL) :
      letI := jL; letI := jLM
      letI := τ.dualLieRingModule (M := W)
      letI := τ.dualLieModule (M := W)
      letI := τ.weightDualEnvelopingModule (M := W) H (adjoint_weightSemisimple H)
      {e : M.obj ≃ₗ[UniversalEnvelopingAlgebra K L]
          τ.weightDualSubmodule (M := W) H (adjoint_weightSemisimple H) //
        ∀ m φ, (e m).val φ = φ.val m} := by
    cases ej
    let e := τ.weightDualReflexiveEnvelopingEquiv H (adjoint_weightSemisimple H) hτ M.property.2.1
    have he : ∀ m φ, (e m).val φ = φ.val m := by intros; rfl
    have q :
        letI := envelopingModule (LieModule.toEnd K L M.obj)
        letI := τ.dualLieRingModule (M := W)
        letI := τ.dualLieModule (M := W)
        letI := τ.weightDualEnvelopingModule (M := W) H (adjoint_weightSemisimple H)
        {e' : M.obj ≃ₗ[UniversalEnvelopingAlgebra K L]
            τ.weightDualSubmodule (M := W) H (adjoint_weightSemisimple H) //
          ∀ m φ, (e' m).val φ = φ.val m} := ⟨e, he⟩
    rw [envelopingModule_roundtrip] at q
    exact q
  have build (j : Module K W)
      (tj : letI := j; IsScalarTower K (UniversalEnvelopingAlgebra K L) W)
      (cj : letI := j; SMulCommClass (UniversalEnvelopingAlgebra K L) K W)
      (ej : j = origK) :
      letI := j; letI := tj; letI := cj
      letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := W)
      letI := lieModuleOfEnveloping (k := K) (g := L) (M := W)
      letI := τ.dualLieRingModule (M := W)
      letI := τ.dualLieModule (M := W)
      letI := τ.weightDualEnvelopingModule (M := W) H (adjoint_weightSemisimple H)
      {e : M.obj ≃ₗ[UniversalEnvelopingAlgebra K L]
          τ.weightDualSubmodule (M := W) H (adjoint_weightSemisimple H) //
        ∀ m φ, (e m).val φ = φ.val m} := by
    cases ej
    exact buildLie _ _ (lieModule_roundtrip (K := K) (L := L) (M := W))
  exact build _ _ _ (scalarRestriction_eq (K := K) (L := L) (M := W))

/-- The canonical objectwise evaluation equivalence. -/
def evalEquiv (M : CategoryO.{u,u,u} K L H (Lie.RootTriangular.nPos H Δ)) :
    M.obj ≃ₗ[UniversalEnvelopingAlgebra K L] (obj H Δ τ hτ (obj H Δ τ hτ M)).obj :=
  (evalEquivData H Δ τ hτ M).val

@[simp] theorem evalEquiv_apply (M : CategoryO.{u,u,u} K L H (Lie.RootTriangular.nPos H Δ))
    (m : M.obj) (φ : (obj H Δ τ hτ M).obj) :
    (evalEquiv H Δ τ hτ M m).val φ = φ.val m :=
  (evalEquivData H Δ τ hτ M).property m φ

/-- Evaluation as an isomorphism in the existing category O. -/
def evalIso (M : CategoryO.{u,u,u} K L H (Lie.RootTriangular.nPos H Δ)) :
    M ≅ obj H Δ τ hτ (obj H Δ τ hτ M) :=
  ObjectProperty.isoMk _ ((evalEquiv H Δ τ hτ M).toModuleIso)

/-- Evaluation is natural, so the restricted double dual is naturally the identity. -/
def bidualIso : 𝟭 (CategoryO.{u,u,u} K L H (Lie.RootTriangular.nPos H Δ)) ≅
    (functor H Δ τ hτ).rightOp ⋙ functor H Δ τ hτ :=
  NatIso.ofComponents (evalIso H Δ τ hτ) (by
    intro M N f
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    apply LinearMap.ext
    intro φ
    change (evalEquiv H Δ τ hτ N (f.hom.hom m)).val φ =
      (evalEquiv H Δ τ hτ M m).val ((map H Δ τ hτ f).hom.hom φ)
    rw [evalEquiv_apply H Δ τ hτ M m]
    exact evalEquiv_apply H Δ τ hτ N (f.hom.hom m) φ)

/-- Restricted duality is an equivalence from O-opposite to O. -/
def equivalence : (CategoryO.{u,u,u} K L H (Lie.RootTriangular.nPos H Δ))ᵒᵖ ≌
    CategoryO.{u,u,u} K L H (Lie.RootTriangular.nPos H Δ) :=
  CategoryTheory.Equivalence.mk (functor H Δ τ hτ) (functor H Δ τ hτ).rightOp
    (NatIso.ofComponents (fun M => (evalIso H Δ τ hτ M.unop).symm.op) (by
      intro M N f
      apply Quiver.Hom.unop_inj
      exact ((bidualIso H Δ τ hτ).inv.naturality f.unop).symm))
    (bidualIso H Δ τ hτ).symm

instance functor_additive : (functor H Δ τ hτ).Additive where
  map_add := by
    intro M N f g
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    apply LinearMap.ext
    intro m
    change φ.val (f.unop.hom.hom m + g.unop.hom.hom m) = _
    exact map_add φ.val _ _

instance functor_isEquivalence : (functor H Δ τ hτ).IsEquivalence :=
  (equivalence H Δ τ hτ).isEquivalence_functor

/-- Restricted duality preserves finite limits in O-opposite. -/
instance functor_preservesFiniteLimits :
    Limits.PreservesFiniteLimits (functor H Δ τ hτ) := inferInstance

/-- Restricted duality preserves finite colimits in O-opposite; in particular it is exact. -/
instance functor_preservesFiniteColimits :
    Limits.PreservesFiniteColimits (functor H Δ τ hτ) := inferInstance

/-- Canonical Chevalley restricted-duality equivalence, with no chosen anti-involution input. -/
def chevalleyEquivalence [IsAlgClosed K] :
    (CategoryO.{u,u,u} K L H (Lie.RootTriangular.nPos H Δ))ᵒᵖ ≌
      CategoryO.{u,u,u} K L H (Lie.RootTriangular.nPos H Δ) :=
  equivalence H Δ (Chevalley.rootAntiInvolution H Δ) (Chevalley.rootAntiInvolution_cartan H Δ)

end CategoryODuality
end BGG






