import BGG.CategoryO.TranslationFunctors
import BGG.CategoryO.ProjectiveTensorCategory
import Mathlib.CategoryTheory.Adjunction.Basic

noncomputable section
namespace BGG.TensorCategoryAdjunction
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open scoped TensorProduct ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
-- The categorical and coefficient types are explicit below.
-- The categorical and coefficient types are explicit below.
variable (E : Type u) [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E] [SMulCommClass (UniversalEnvelopingAlgebra K L) K E] [Module.Finite K E]

def homObj (X : (CategoryO.{u,u,u} K L H (nPos H Δ))) : (CategoryO.{u,u,u} K L H (nPos H Δ)) := by
  letI := internalHomEnvelopingModule (K := K) (L := L) (E := E) (M := X.obj)
  letI := internalHomEnvelopingModule_tower (K := K) (L := L) (E := E) (M := X.obj)
  letI := internalHomEnvelopingModule_comm (K := K) (L := L) (E := E) (M := X.obj)
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := E)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := E)
  exact ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) (E →ₗ[K] X.obj), categoryOProperty_of_isInCategoryO H Δ
    (IsInCategoryO.internalHom_finite_weight H (nPos H Δ)
      (FiniteRepresentation.weightSemisimple (M := E) H) X.property)⟩

def homFunctor : (CategoryO.{u,u,u} K L H (nPos H Δ)) ⥤ (CategoryO.{u,u,u} K L H (nPos H Δ)) where
  obj := homObj H Δ E
  map {X Y} f := by
    letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=X.obj)
    letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=Y.obj)
    exact ObjectProperty.homMk (ModuleCat.ofHom
    (internalHomPostcompose (K := K) (L := L) (E := E) (M := X.obj) (N := Y.obj) f.hom.hom))
  map_id X := by apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; ext v e; rfl
  map_comp f g := by apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; ext v e; rfl

def homEquiv (X Y : (CategoryO.{u,u,u} K L H (nPos H Δ))) :
    ((TranslationFunctors.tensorFunctor H Δ E).obj X ⟶ Y) ≃ (X ⟶ (homFunctor H Δ E).obj Y) where
  toFun f := by
    letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=Y.obj)
    exact ObjectProperty.homMk (ModuleCat.ofHom (tensorHomCurry
    (K := K) (L := L) (M := X.obj) (N := Y.obj) (E := E) f.hom.hom))
  invFun g := by
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=E) (N:=X.obj)
    exact ObjectProperty.homMk (ModuleCat.ofHom (tensorHomUncurry
    (K := K) (L := L) (M := X.obj) (N := Y.obj) (E := E) g.hom.hom))
  left_inv f := by
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=E) (N:=X.obj)
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change tensorHomUncurry (tensorHomCurry f.hom.hom) t = f.hom.hom t
    induction t using TensorProduct.induction_on with
    | zero => exact (map_zero (tensorHomUncurry (tensorHomCurry f.hom.hom))).trans (map_zero f.hom.hom).symm
    | tmul e x => rfl
    | add a b ha hb => exact ((tensorHomUncurry (tensorHomCurry f.hom.hom)).map_add a b).trans ((congrArg₂ (· + ·) ha hb).trans (f.hom.hom.map_add a b).symm)
  right_inv g := by apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; ext x e; rfl

def adjunction : TranslationFunctors.tensorFunctor H Δ E ⊣ homFunctor H Δ E :=
  Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv H Δ E
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      change tensorHomUncurry (g.hom.hom.comp f.hom.hom) t =
        tensorHomUncurry g.hom.hom (tensorEnvelopingMap (LinearMap.id (M := E)) f.hom.hom t)
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul e x => rfl
      | add a b ha hb => simp only [map_add,ha,hb]
    homEquiv_naturality_right := by
      intro X Y Y' f g
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      ext x e
      rfl }

section Dual
attribute [-instance] LinearMap.instSMul LinearMap.instDistribMulAction
local instance dualModule : Module (UniversalEnvelopingAlgebra K L) (Module.Dual K E) :=
  Contragredient.envelopingModule (K := K) (L := L) (M := E)
local instance dualTower : IsScalarTower K (UniversalEnvelopingAlgebra K L) (Module.Dual K E) :=
  Contragredient.tower (K := K) (L := L) (M := E)
local instance dualComm : SMulCommClass (UniversalEnvelopingAlgebra K L) K (Module.Dual K E) :=
  Contragredient.comm (K := K) (L := L) (M := E)

def dualTensorIso : TranslationFunctors.tensorFunctor H Δ (Module.Dual K E) ≅ homFunctor H Δ E :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _
    (contragredientTensorHomEquiv (K := K) (L := L) (E := E) (M := X.obj)).toModuleIso) (by
    intro X Y f
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change (contragredientTensorHomEquiv (K:=K) (L:=L) (E:=E) (M:=Y.obj)) (tensorEnvelopingMap (LinearMap.id (M:=Module.Dual K E)) f.hom.hom t) =
      internalHomPostcompose (E:=E) f.hom.hom ((contragredientTensorHomEquiv (K:=K) (L:=L) (E:=E) (M:=X.obj)) t)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul φ x =>
      apply LinearMap.ext
      intro e
      change (φ e) • f.hom.hom x = f.hom.hom ((φ e) • x)
      exact ((f.hom.hom.restrictScalars K).map_smul (φ e) x).symm)

end Dual
attribute [instance] LinearMap.instSMul LinearMap.instDistribMulAction
end BGG.TensorCategoryAdjunction
