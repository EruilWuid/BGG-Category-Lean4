import BGG.CategoryO.TranslationFunctors
import Mathlib.CategoryTheory.Adjunction.Basic

/-! A central block inclusion is both left and right adjoint to generalized central projection. -/
noncomputable section
namespace BGG.CentralProjectionHom
open CategoryTheory BGG.CategoryO LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
set_option maxHeartbeats 1600000

/-- Every vector of a bundled central-block object belongs to its indicated component. -/
theorem mem_component (N : CentralCategory H Δ χ) (x : N.obj) :
    x ∈ Center.centralCharacterSpace (M := N.obj) χ :=
  (mem_centralCharacterSpace_iff_smul N.obj χ x).2 (fun z => N.property.2 z x)

/-- A map into a pure target equals its restriction composed with the source projection. -/
theorem factor_to_pure (X : CategoryO.{u,u,u} K L H (nPos H Δ)) (N : CentralCategory H Δ χ)
    (f : X ⟶ (centralCategoryToO H Δ χ).obj N) (x : X.obj) :
    f.hom.hom (CentralProjectionExact.projection H Δ X.property χ x).val = f.hom.hom x := by
  have h := CentralProjectionExact.naturality H Δ X.property N.property.1 f.hom.hom χ x
  have hp := CentralProjectionExact.projection_mem H Δ N.property.1 (mem_component H Δ χ N (f.hom.hom x))
  exact (congrArg Subtype.val h).trans (congrArg Subtype.val hp)

/-- Maps from a projected object to a block object extend uniquely by the source projection. -/
def toPure (X : CategoryO.{u,u,u} K L H (nPos H Δ)) (N : CentralCategory H Δ χ) :
    ((TranslationFunctors.projection H Δ χ).obj X ⟶ N) ≃ₗ[K]
      (X ⟶ (centralCategoryToO H Δ χ).obj N) where
  toFun f := ObjectProperty.homMk (ModuleCat.ofHom
    (f.hom.hom.comp (CentralProjectionExact.projection H Δ X.property χ)))
  invFun f := ObjectProperty.homMk (ModuleCat.ofHom
    (f.hom.hom.comp (Center.centralCharacterSpace (M := X.obj) χ).subtype))
  left_inv f := by
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
    intro x
    change f.hom.hom (CentralProjectionExact.projection H Δ X.property χ x.val) = f.hom.hom x
    exact congrArg (fun t => f.hom.hom t) (CentralProjectionExact.projection_mem H Δ X.property (χ := (χ : _ → K)) x.property)
  right_inv f := by
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
    exact factor_to_pure H Δ χ X N f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A map out of a pure object lands in the same central component of its target. -/
def fromPure (N : CentralCategory H Δ χ) (X : CategoryO.{u,u,u} K L H (nPos H Δ)) :
    ((centralCategoryToO H Δ χ).obj N ⟶ X) ≃ₗ[K]
      (N ⟶ (TranslationFunctors.projection H Δ χ).obj X) where
  toFun f := ObjectProperty.homMk (ModuleCat.ofHom
    (f.hom.hom.codRestrict (Center.centralCharacterSpace (M := X.obj) χ)
      (fun x => CentralProjectionExact.preserves f.hom.hom χ x (mem_component H Δ χ N x))))
  invFun f := ObjectProperty.homMk (ModuleCat.ofHom
    ((Center.centralCharacterSpace (M := X.obj) χ).subtype.comp f.hom.hom))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection is left adjoint to the block inclusion. -/
def projectionLeft : TranslationFunctors.projection H Δ χ ⊣ centralCategoryToO H Δ χ :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun X N => (toPure H Δ χ X N).toEquiv
    homEquiv_naturality_left_symm := fun _ _ => rfl
    homEquiv_naturality_right := fun _ _ => rfl }

/-- Inclusion is also left adjoint to projection. -/
def projectionRight : centralCategoryToO H Δ χ ⊣ TranslationFunctors.projection H Δ χ :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun N X => (fromPure H Δ χ N X).toEquiv
    homEquiv_naturality_left_symm := fun _ _ => rfl
    homEquiv_naturality_right := fun _ _ => rfl }
end BGG.CentralProjectionHom
