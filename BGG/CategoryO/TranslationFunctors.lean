import BGG.CategoryO.CentralCategory
import BGG.CategoryO.ProjectiveGlobal
import BGG.CategoryO.CentralProjectionExact
import BGG.CategoryO.TensorFinite
import BGG.Enveloping.TensorExact
import BGG.Center.DominantOrbit
import BGG.Verma.ExtremalWeights

/-! Translation between actual central blocks by tensoring and central projection. -/
noncomputable section
namespace BGG.TranslationFunctors
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open scoped TensorProduct ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
-- The left module structures are for the full enveloping algebra.
-- Source and target characters are algebra maps from the enveloping center.
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
set_option maxHeartbeats 1600000

/-- The actual generalized central summand, bundled in its central category. -/
def projectObj (ψ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) (X : CategoryO.{u,u,u} K L H (nPos H Δ)) : CentralCategory H Δ ψ := by
  let S := Center.centralCharacterSpace (M := X.obj) ψ
  refine ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) S, categoryOProperty_of_isInCategoryO H Δ (X.property.submodule S), ?_⟩
  intro z x
  obtain ⟨m, hm⟩ := (mem_centralCharacterSpace_iff_smul X.obj ψ x.val).1 x.property z
  exact ⟨m, Subtype.ext hm⟩

/-- Generalized central projection on objects and morphisms. -/
def projection (ψ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) : CategoryO.{u,u,u} K L H (nPos H Δ) ⥤ CentralCategory H Δ ψ where
  obj := projectObj H Δ ψ
  map f := ObjectProperty.homMk (ModuleCat.ofHom (CentralProjectionExact.restrictMap f.hom.hom ψ))
  map_id _ := by apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl

variable (E : Type u) [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E] [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E] [Module.Finite K E]

section Tensor
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
local instance tensorModule (X : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) : Module (UniversalEnvelopingAlgebra K L) (E ⊗[K] X) :=
  tensorEnvelopingModule (K := K) (L := L)
local instance tensorTower (X : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) : IsScalarTower K (UniversalEnvelopingAlgebra K L) (E ⊗[K] X) :=
  tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := E) (N := X)
local instance tensorComm (X : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) : SMulCommClass (UniversalEnvelopingAlgebra K L) K (E ⊗[K] X) :=
  tensorEnvelopingModule_smulCommClass (K := K) (L := L) (M := E) (N := X)

/-- Diagonal tensoring with a finite module, bundled in the whole category O. -/
def tensorObj (X : CategoryO.{u,u,u} K L H (nPos H Δ)) : CategoryO.{u,u,u} K L H (nPos H Δ) := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  exact ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) (E ⊗[K] X.obj), categoryOProperty_of_isInCategoryO H Δ
    (IsInCategoryO.tensor_finite_weight H (nPos H Δ)
      (FiniteRepresentation.weightSemisimple (M := E) H) X.property)⟩

/-- Tensoring a morphism uses identity on the finite factor and the actual diagonal (UniversalEnvelopingAlgebra K L)-actions. -/
def tensorFunctor : CategoryO.{u,u,u} K L H (nPos H Δ) ⥤ CategoryO.{u,u,u} K L H (nPos H Δ) where
  obj := tensorObj H Δ E
  map f := ObjectProperty.homMk (ModuleCat.ofHom
    (tensorEnvelopingMap (LinearMap.id (R := (UniversalEnvelopingAlgebra K L)) (M := E)) f.hom.hom))
  map_id X := by
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
    intro t
    change tensorEnvelopingMap (LinearMap.id (R := (UniversalEnvelopingAlgebra K L)) (M := E)) (LinearMap.id (R := (UniversalEnvelopingAlgebra K L)) (M := X.obj)) t = t
    induction t using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul e x => rfl
    | add x y hx hy => rw [map_add,hx,hy]
  map_comp f g := by
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
    intro t
    change tensorEnvelopingMap (LinearMap.id (R := (UniversalEnvelopingAlgebra K L)) (M := E)) (g.hom.hom.comp f.hom.hom) t =
      tensorEnvelopingMap (LinearMap.id (R := (UniversalEnvelopingAlgebra K L)) (M := E)) g.hom.hom
        (tensorEnvelopingMap (LinearMap.id (R := (UniversalEnvelopingAlgebra K L)) (M := E)) f.hom.hom t)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e x => rfl
    | add x y hx hy => simp only [map_add,hx,hy]
end Tensor
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction

/-- The block-to-block tensor-projection construction for a general finite factor. -/
def between (χ ψ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) : CentralCategory H Δ χ ⥤ CentralCategory H Δ ψ :=
  centralCategoryToO H Δ χ ⋙ tensorFunctor H Δ E ⋙ projection H Δ ψ

/-- The whole-category version first projects to the source, and finally includes the target. -/
def onO (χ ψ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) : CategoryO.{u,u,u} K L H (nPos H Δ) ⥤ CategoryO.{u,u,u} K L H (nPos H Δ) :=
  projection H Δ χ ⋙ between H Δ E χ ψ ⋙ centralCategoryToO H Δ ψ

section Exact
-- Both central characters are explicit parameters of each preservation theorem.


/-- Exact pairs in the source block remain exact as actual target-block module maps. -/
theorem map_exact (χ ψ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) {X Y Z : CentralCategory H Δ χ} (f : X ⟶ Y) (g : Y ⟶ Z) (he : Function.Exact f.hom.hom g.hom.hom) :
    Function.Exact ((between H Δ E χ ψ).map f).hom.hom ((between H Δ E χ ψ).map g).hom.hom := by
  let A := (centralCategoryToO H Δ χ ⋙ tensorFunctor H Δ E)
  exact CentralProjectionExact.restrict_exact H Δ (A.obj X).property (A.obj Y).property
    (A.map f).hom.hom (A.map g).hom.hom
    (tensorEnvelopingMap_exact_left (E := E) f.hom.hom g.hom.hom he) ψ

theorem map_surjective (χ ψ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) {X Y : CentralCategory H Δ χ} (f : X ⟶ Y) (hf : Function.Surjective f.hom.hom) :
    Function.Surjective ((between H Δ E χ ψ).map f).hom.hom := by
  let A := (centralCategoryToO H Δ χ ⋙ tensorFunctor H Δ E)
  exact CentralProjectionExact.restrict_surjective H Δ (A.obj X).property (A.obj Y).property
    (A.map f).hom.hom (tensorEnvelopingMap_surjective_left (E := E) f.hom.hom hf) ψ

theorem map_injective (χ ψ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) {X Y : CentralCategory H Δ χ} (f : X ⟶ Y) (hf : Function.Injective f.hom.hom) :
    Function.Injective ((between H Δ E χ ψ).map f).hom.hom := by
  intro x y h
  apply Subtype.ext
  exact (Module.Flat.lTensor_preserves_injective_linearMap (M := E) (f.hom.hom.restrictScalars K) hf)
    (congrArg Subtype.val h)
end Exact

/-- Dominant highest weight selected on the ordinary Weyl orbit of the compatible difference. -/
def representative (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam)) :
    H →ₗ[K] K := (Center.exists_dominantIntegral_in_weyl_orbit H Δ h).choose • (mu-lam)

theorem representative_dominant (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam)) :
    DominantIntegral H Δ (representative H Δ lam mu h) :=
  (Center.exists_dominantIntegral_in_weyl_orbit H Δ h).choose_spec

/-- Humphreys 7.1 block translation for any compatible pair of weights. -/
def translation (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam)) :
    CentralCategory H Δ (Center.centralCharacter H Δ lam) ⥤ CentralCategory H Δ (Center.centralCharacter H Δ mu) := by
  let ν := representative H Δ lam mu h
  letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ ν (representative_dominant H Δ lam mu h)
  exact between H Δ (Verma.SimpleQuotient H Δ ν) (Center.centralCharacter H Δ lam) (Center.centralCharacter H Δ mu)
end BGG.TranslationFunctors
