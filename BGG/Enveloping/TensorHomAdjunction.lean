import BGG.CategoryO.ProjectiveTensor
import BGG.Enveloping.TensorExact
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-! Diagonal tensor and internal Hom on the full enveloping module category. -/

noncomputable section

namespace BGG.EnvelopingTensorHom

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped TensorProduct ModuleCat.Algebra

universe u

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L]
variable (E : Type u) [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]

local notation "U" => UniversalEnvelopingAlgebra K L
local instance tensorModule (X : ModuleCat.{u} U) : Module U (E ⊗[K] X) := tensorEnvelopingModule

local instance homModule (X : ModuleCat.{u} U) : Module U (E →ₗ[K] X) := internalHomEnvelopingModule

/-- Left tensor product with the diagonal action of the enveloping algebra. -/
def tensorFunctor : ModuleCat.{u} U ⥤ ModuleCat.{u} U where
  obj X := ModuleCat.of U (E ⊗[K] X)
  map f := ModuleCat.ofHom (tensorEnvelopingMap (LinearMap.id (R := U) (M := E)) f.hom)
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e x => rfl
    | add t s ht hs => simpa only [map_add, ht, hs]
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e x => rfl
    | add t s ht hs => simpa only [map_add, ht, hs]

/-- Internal Hom equipped with the commutator action. -/
def homFunctor : ModuleCat.{u} U ⥤ ModuleCat.{u} U where
  obj X := ModuleCat.of U (E →ₗ[K] X)
  map f := ModuleCat.ofHom (internalHomPostcompose (E := E) f.hom)
  map_id X := by apply ModuleCat.hom_ext; ext f e; rfl
  map_comp f g := by apply ModuleCat.hom_ext; ext h e; rfl

/-- The restricted field action on internal Hom is ordinary scalar multiplication of maps. -/
def homScalarEquiv (Y : ModuleCat.{u} U) : (homFunctor E).obj Y ≃ₗ[K] (E →ₗ[K] Y) where
  toFun f := f
  invFun f := f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a f := by
    letI := homModule E Y
    letI := internalHomEnvelopingModule_tower (K := K) (L := L) (E := E) (M := Y)
    change (homModule E Y).smul (algebraMap K U a) f = a • (show E →ₗ[K] Y from f)
    exact algebraMap_smul U a (show E →ₗ[K] Y from f)

/-- In scalar coordinates, the Lie action is the commutator on internal Hom. -/
theorem homScalarEquiv_iota (Y : ModuleCat.{u} U) (x : L) (f : (homFunctor E).obj Y) (e : E) :
    homScalarEquiv E Y (UniversalEnvelopingAlgebra.ι K x • f) e =
      UniversalEnvelopingAlgebra.ι K x • homScalarEquiv E Y f e -
        homScalarEquiv E Y f (UniversalEnvelopingAlgebra.ι K x • e) :=
  internalHom_iota_apply x (homScalarEquiv E Y f) e

/-- Equivariant currying and uncurrying. -/
def homEquiv (X Y : ModuleCat.{u} U) : ((tensorFunctor E).obj X ⟶ Y) ≃ (X ⟶ (homFunctor E).obj Y) where
  toFun f := ModuleCat.ofHom (tensorHomCurry f.hom)
  invFun f := ModuleCat.ofHom (tensorHomUncurry f.hom)
  left_inv f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change tensorHomUncurry (tensorHomCurry f.hom) t = f.hom t
    induction t using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (f.hom.map_zero).symm
    | tmul e x => rfl
    | add t s ht hs =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ht hs).trans (f.hom.map_add t s).symm)
  right_inv f := by apply ModuleCat.hom_ext; ext x e; rfl

/-- The tensor–Hom adjunction in the full module category. -/
def adjunction : tensorFunctor (K := K) (L := L) E ⊣ homFunctor E :=
  Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv E
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      change tensorHomUncurry (g.hom.comp f.hom) t =
        tensorHomUncurry g.hom (tensorEnvelopingMap (LinearMap.id (M := E)) f.hom t)
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul e x => rfl
      | add t s ht hs => simp only [map_add, ht, hs]
    homEquiv_naturality_right := by
      intro X Y Y' f g
      apply ModuleCat.hom_ext
      ext x e
      rfl }

local instance tensorAdditive : (tensorFunctor (K := K) (L := L) E).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change tensorEnvelopingMap (LinearMap.id (M := E)) (f.hom + g.hom) t =
      (tensorEnvelopingMap (LinearMap.id (M := E)) f.hom +
        tensorEnvelopingMap (LinearMap.id (M := E)) g.hom) t
    induction t using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul e x =>
      change e ⊗ₜ[K] (f.hom x + g.hom x) = e ⊗ₜ[K] f.hom x + e ⊗ₜ[K] g.hom x
      exact TensorProduct.tmul_add _ _ _
    | add t s ht hs =>
      rw [map_add, map_add, ht, hs]

local instance homLinear : (homFunctor (K := K) (L := L) E).Linear K where
  map_smul := by
    intro X Y f r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    apply LinearMap.ext
    intro e
    letI := homModule E Y
    letI := internalHomEnvelopingModule_tower (K := K) (L := L) (E := E) (M := Y)
    change (algebraMap K U r) • f.hom ((show E →ₗ[K] X from h) e) =
      ((homModule E Y).smul (algebraMap K U r) (internalHomPostcompose (E := E) f.hom h)) e
    have hscalar : (homModule E Y).smul (algebraMap K U r) (internalHomPostcompose (E := E) f.hom h) =
        r • internalHomPostcompose (E := E) f.hom h := algebraMap_smul U r _
    rw [hscalar] <;> rfl

local instance tensorLeftAdjoint : (tensorFunctor (K := K) (L := L) E).IsLeftAdjoint :=
  (adjunction E).isLeftAdjoint

local instance homRightAdjoint : (homFunctor (K := K) (L := L) E).IsRightAdjoint :=
  (adjunction E).isRightAdjoint

local instance homAdditive : (homFunctor (K := K) (L := L) E).Additive :=
  (homFunctor E).additive_of_preserves_binary_products

local instance tensorPreservesFiniteLimits : PreservesFiniteLimits (tensorFunctor (K := K) (L := L) E) := by
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
  intro S hS
  refine ⟨(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    (tensorEnvelopingMap_exact_left (E := E) _ _
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact)), ?_⟩
  apply (ModuleCat.mono_iff_injective _).mpr
  have hf : Function.Injective S.f := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := E) (S.f.hom.restrictScalars K)
    hf

local instance homPreservesFiniteColimits : PreservesFiniteColimits (homFunctor (K := K) (L := L) E) := by
  apply (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr
  intro S hS
  have hker := ((S.map (homFunctor E)).exact_and_mono_f_iff_f_is_kernel).mpr
    ⟨KernelFork.mapIsLimit _ hS.fIsKernel (homFunctor E)⟩
  exact ⟨hker.1, (ModuleCat.epi_iff_surjective _).mpr
    (internalHomPostcompose_surjective (E := E) _ ((ModuleCat.epi_iff_surjective _).mp hS.epi_g))⟩

local instance envelopingHasExt : HasExt.{u} (ModuleCat.{u} U) := hasExt_of_enoughProjectives.{u} _

/-- The tensor–Hom adjunction on native Ext groups in every degree. -/
def extEquiv (X Y : ModuleCat.{u} U) (n : ℕ) : Ext ((tensorFunctor E).obj X) Y n ≃ₗ[K]
    Ext X ((homFunctor E).obj Y) n := (adjunction E).extLinearEquiv K

end BGG.EnvelopingTensorHom
