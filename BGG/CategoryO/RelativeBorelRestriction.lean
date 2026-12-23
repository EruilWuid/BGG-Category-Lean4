import BGG.CategoryO.RelativeBorel
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-! Exact restriction of native category O to Cartan-weight modules for the upper Borel. -/

noncomputable section

namespace BGG.RelativeBorel

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Uᵇ" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "O" => BGG.CategoryO K L H (nPos H Δ)
local notation "W" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)
local notation "e" => cartanEquiv H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- The ordinary enveloping restriction from the ambient Lie algebra to its Borel. -/
abbrev restriction : ModuleCat.{u} U ⥤ ModuleCat.{u} Uᵇ :=
  ModuleCat.restrictScalars (PBW.envelopingMap (bPos H Δ).incl).toRingHom

/-- Exactness of Borel restriction follows from the unchanged underlying linear maps. -/
theorem restriction_exact : PreservesFiniteLimits (restriction H Δ) ∧
    PreservesFiniteColimits (restriction H Δ) := by
  apply ((CategoryTheory.Functor.exact_tfae (restriction H Δ)).out 2 4).mp
  intro S hS
  rw [CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact hS

/-- Restricting the enveloping action preserves the underlying field vector space. -/
def restrictionScalars (X : ModuleCat.{u} U) : (restriction H Δ).obj X ≃ₗ[K] X where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    let m : X := x
    change PBW.envelopingMap (bPos H Δ).incl (algebraMap K Uᵇ a) • m = algebraMap K U a • m
    rw [AlgHom.commutes]

/-- Translate an ordinary Cartan weight to the actual Cartan inside the Borel. -/
def restrictWeight (χ : H →ₗ[K] K) : cartan H Δ →ₗ[K] K :=
  χ.comp (e).symm.toLinearMap

/-- An ordinary ambient weight vector keeps its weight after Cartan identification. -/
theorem restriction_weight (X : ModuleCat.{u} U) (χ : H →ₗ[K] K)
    (x : LieModule.weightSpace X χ) :
    (restrictionScalars H Δ X).symm x.val ∈
      LieModule.weightSpace ((restriction H Δ).obj X) (restrictWeight H Δ χ) := by
  rw [LieModule.mem_weightSpace]
  intro t
  let f := restrictionScalars H Δ X
  apply f.injective
  rw [f.map_smul]
  change PBW.envelopingMap (bPos H Δ).incl (UniversalEnvelopingAlgebra.ι K (t : bPos H Δ)) •
      f (f.symm x.val) = χ ((e).symm t) • f (f.symm x.val)
  rw [PBW.envelopingMap_iota,f.apply_symm_apply]
  exact (LieModule.mem_weightSpace χ x.val).mp x.property ((e).symm t)

/-- Restriction sends any ambient weight module to a Borel weight module. -/
theorem restriction_property (X : ModuleCat.{u} U) (hX : WeightSemisimple K H X) :
    RelativeWeightModules.property K (bPos H Δ) (cartan H Δ) ((restriction H Δ).obj X) := by
  let Y := (restriction H Δ).obj X
  let f := (restrictionScalars H Δ X).symm.toLinearMap
  have hle : (⨆ χ : H →ₗ[K] K, (LieModule.weightSpace X χ).toSubmodule).map f ≤
      ⨆ ψ : cartan H Δ →ₗ[K] K, (LieModule.weightSpace Y ψ).toSubmodule := by
    rw [Submodule.map_iSup]
    apply iSup_le
    intro χ
    rintro v ⟨x,hx,rfl⟩
    exact Submodule.mem_iSup_of_mem (restrictWeight H Δ χ) (restriction_weight H Δ X χ ⟨x,hx⟩)
  rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr hX,Submodule.map_top,
    LinearMap.range_eq_top.mpr (restrictionScalars H Δ X).symm.surjective] at hle
  exact LieSubmodule.iSup_toSubmodule_eq_top.mp (top_le_iff.mp hle)

/-- Native category O restricts to the relative Borel weight category. -/
def fromO : O ⥤ W :=
  (RelativeWeightModules.property K (bPos H Δ) (cartan H Δ)).lift
    (categoryOInclusion K L H (nPos H Δ) ⋙ restriction H Δ)
    (fun X => restriction_property H Δ X.obj X.property.2.1)

instance fromO_additive : (fromO H Δ).Additive where
  map_add := rfl

instance fromO_preservesFiniteLimits : PreservesFiniteLimits (fromO H Δ) := by
  let J := RelativeWeightModules.inclusion K (bPos H Δ) (cartan H Δ)
  letI : PreservesFiniteLimits (restriction H Δ) := (restriction_exact H Δ).1
  letI : PreservesFiniteLimits ((fromO H Δ) ⋙ J) :=
    inferInstanceAs (PreservesFiniteLimits (categoryOInclusion K L H (nPos H Δ) ⋙ restriction H Δ))
  exact preservesFiniteLimits_of_reflects_of_preserves (fromO H Δ) J

instance fromO_preservesFiniteColimits : PreservesFiniteColimits (fromO H Δ) := by
  let J := RelativeWeightModules.inclusion K (bPos H Δ) (cartan H Δ)
  letI : PreservesFiniteColimits (restriction H Δ) := (restriction_exact H Δ).2
  letI : PreservesFiniteColimits ((fromO H Δ) ⋙ J) :=
    inferInstanceAs (PreservesFiniteColimits (categoryOInclusion K L H (nPos H Δ) ⋙ restriction H Δ))
  exact preservesFiniteColimits_of_reflects_of_preserves (fromO H Δ) J

end BGG.RelativeBorel