import BGG.Weight.RestrictedDual
import Mathlib.Algebra.DirectSum.Module

/-! Embedding the finite-support graded dual into the full algebraic dual. -/
noncomputable section
namespace BGG
variable {K H M : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [LieRing.IsNilpotent H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]

local instance : DecidableEq (H →ₗ[K] K) := Classical.decEq _

private theorem weight_isInternal (hM : WeightSemisimple K H M) :
    DirectSum.IsInternal (fun χ : H →ₗ[K] K => (LieModule.weightSpace M χ).toSubmodule) := by
  classical
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (weightSpaces_iSupIndep K H M) (LieSubmodule.iSup_toSubmodule_eq_top.mpr hM)

/-- The canonical internal ordinary weight decomposition. -/
def weightDecompositionEquiv (hM : WeightSemisimple K H M) :
    M ≃ₗ[K] (Π₀ χ : H →ₗ[K] K, LieModule.weightSpace M χ) := by
  classical
  exact (LinearEquiv.ofBijective (DirectSum.coeLinearMap
    (fun χ : H →ₗ[K] K => (LieModule.weightSpace M χ).toSubmodule)) (weight_isInternal hM)).symm

/-- Projection to one ordinary weight component. -/
def weightProjection (hM : WeightSemisimple K H M) (χ : H →ₗ[K] K) :
    M →ₗ[K] LieModule.weightSpace M χ :=
  (DFinsupp.lapply χ).comp (weightDecompositionEquiv hM).toLinearMap

@[simp] theorem weightProjection_same (hM : WeightSemisimple K H M)
    (χ : H →ₗ[K] K) (x : LieModule.weightSpace M χ) : weightProjection hM χ x = x := by
  classical
  exact (weight_isInternal hM).ofBijective_coeLinearMap_same x

@[simp] theorem weightProjection_ne (hM : WeightSemisimple K H M)
    (χ ψ : H →ₗ[K] K) (h : ψ ≠ χ) (x : LieModule.weightSpace M ψ) :
    weightProjection hM χ x = 0 := by
  classical
  exact (weight_isInternal hM).ofBijective_coeLinearMap_of_ne h x

/-- Extend a functional by zero on all other ordinary weight components. -/
def weightDualExtension (hM : WeightSemisimple K H M) (χ : H →ₗ[K] K) :
    Module.Dual K (LieModule.weightSpace M χ) →ₗ[K] Module.Dual K M :=
  (weightProjection hM χ).dualMap

/-- The restricted dual as an actual subspace of the full dual. -/
def restrictedDualToDual (hM : WeightSemisimple K H M) :
    RestrictedDual K H M →ₗ[K] Module.Dual K M := by
  classical
  exact DFinsupp.lsum K (weightDualExtension hM)

@[simp] theorem restrictedDualToDual_single (hM : WeightSemisimple K H M)
    (χ : H →ₗ[K] K) (φ : Module.Dual K (LieModule.weightSpace M χ)) :
    restrictedDualToDual hM (DFinsupp.single χ φ) = weightDualExtension hM χ φ := by
  classical
  exact DFinsupp.lsum_single K _ _ _

@[simp] theorem restrictedDualToDual_restrict (hM : WeightSemisimple K H M)
    (v : RestrictedDual K H M) (χ : H →ₗ[K] K) (x : LieModule.weightSpace M χ) :
    restrictedDualToDual hM v x = v χ x := by
  classical
  have he : ((LieModule.weightSpace M χ).toSubmodule.subtype.dualMap).comp
      (restrictedDualToDual hM) = DFinsupp.lapply χ := by
    apply DFinsupp.lhom_ext
    intro ψ φ
    ext x
    by_cases h : ψ = χ
    · subst ψ
      simp [weightDualExtension, LinearMap.dualMap_apply]
    · simp [weightDualExtension, LinearMap.dualMap_apply, weightProjection_ne hM ψ χ (Ne.symm h),
        DFinsupp.single_eq_of_ne h, h]
  exact LinearMap.congr_fun (LinearMap.congr_fun he v) x

theorem restrictedDualToDual_injective (hM : WeightSemisimple K H M) :
    Function.Injective (restrictedDualToDual hM) := by
  intro v w h
  ext χ x
  simpa using congrArg (fun φ : Module.Dual K M => φ (x : M)) h

/-- Linear maps on a weight module are determined on the individual weight spaces. -/
theorem linearMap_ext_weight {V : Type*} [AddCommGroup V] [Module K V]
    (hM : WeightSemisimple K H M) (f g : M →ₗ[K] V)
    (h : ∀ (χ : H →ₗ[K] K) (x : LieModule.weightSpace M χ), f x = g x) : f = g := by
  have hk : (⊤ : Submodule K M) ≤ LinearMap.ker (f-g) := by
    rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr hM]
    exact iSup_le fun χ x hx => sub_eq_zero.mpr (h χ ⟨x,hx⟩)
  ext x
  exact sub_eq_zero.mp (hk (by trivial))

/-- A weight module with finite-dimensional weight spaces is isomorphic to its
weightwise double dual; this includes the original module, not only its decomposition. -/
def weightModuleDoubleDualEquiv (hM : WeightSemisimple K H M)
    [∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace M χ)] :
    M ≃ₗ[K] (Π₀ χ : H →ₗ[K] K, Module.Dual K (Module.Dual K (LieModule.weightSpace M χ))) :=
  (weightDecompositionEquiv hM).trans restrictedDoubleDualEquiv

end BGG


