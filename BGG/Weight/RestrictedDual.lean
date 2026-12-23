import BGG.Weight.ExactCharacter
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.DFinsupp

/-! The restricted dual is the direct sum of the duals of ordinary weight spaces.
This file establishes the graded linear algebra, before choosing a transpose Lie action. -/
noncomputable section
namespace BGG
variable {K H M N P : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]
  [AddCommGroup N] [Module K N] [LieRingModule H N] [LieModule K H N]
  [AddCommGroup P] [Module K P] [LieRingModule H P] [LieModule K H P]

/-- Finite weight support, with no finite dimensionality requirement on the original module. -/
abbrev RestrictedDual (K H M : Type*) [Field K] [LieRing H] [LieAlgebra K H]
    [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M] :=
  Π₀ χ : H →ₗ[K] K, Module.Dual K (LieModule.weightSpace M χ)

/-- Pullback of functionals, separately on each ordinary weight space. -/
def restrictedDualMap (f : M →ₗ⁅K,H⁆ N) : RestrictedDual K H N →ₗ[K] RestrictedDual K H M :=
  DFinsupp.mapRange.linearMap fun χ => (weightSpaceMap f χ).dualMap

@[simp] theorem restrictedDualMap_apply (f : M →ₗ⁅K,H⁆ N)
    (v : RestrictedDual K H N) (χ : H →ₗ[K] K) (x : LieModule.weightSpace M χ) :
    restrictedDualMap f v χ x = v χ (weightSpaceMap f χ x) := rfl

@[simp] theorem restrictedDualMap_id :
    restrictedDualMap ((LieModuleHom.id : M →ₗ⁅K,H⁆ M)) = LinearMap.id := by
  ext v χ x
  rfl

@[simp] theorem restrictedDualMap_comp (f : M →ₗ⁅K,H⁆ N) (g : N →ₗ⁅K,H⁆ P) :
    restrictedDualMap (g.comp f) = (restrictedDualMap f).comp (restrictedDualMap g) := by
  ext v χ x
  rfl

/-- Genuine finite-dimensional weight spaces are reflexive, via evaluation. -/
def weightDoubleDualEquiv (χ : H →ₗ[K] K)
    [Module.Finite K (LieModule.weightSpace M χ)] :
    LieModule.weightSpace M χ ≃ₗ[K]
      Module.Dual K (Module.Dual K (LieModule.weightSpace M χ)) :=
  Module.evalEquiv K _

/-- Evaluation on all weights gives an equivalence of the corresponding direct sums. -/
def restrictedDoubleDualEquiv [∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace M χ)] :
    (Π₀ χ : H →ₗ[K] K, LieModule.weightSpace M χ) ≃ₗ[K]
    (Π₀ χ : H →ₗ[K] K, Module.Dual K (Module.Dual K (LieModule.weightSpace M χ))) :=
  DFinsupp.mapRange.linearEquiv fun χ => weightDoubleDualEquiv χ

/-- Equality of graded character coefficients of the restricted dual. -/
theorem restrictedDual_coefficient (χ : H →ₗ[K] K)
    [Module.Finite K (LieModule.weightSpace M χ)] :
    Module.finrank K (Module.Dual K (LieModule.weightSpace M χ)) = weightCharacter (M := M) χ :=
  Subspace.dual_finrank_eq

/-- Weightwise exactness reverses under duality. -/
theorem weightDual_range_eq_ker [LieRing.IsNilpotent H]
    (f : M →ₗ⁅K,H⁆ N) (g : N →ₗ⁅K,H⁆ P)
    (hf : Function.Injective f)
    (hex : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap) (χ : H →ₗ[K] K) :
    LinearMap.range (weightSpaceMap g χ).dualMap = LinearMap.ker (weightSpaceMap f χ).dualMap := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range, weightSpaceMap_range_eq_ker f g hf hex χ]

/-- A surjection of weight modules induces an injection of restricted duals. -/
theorem restrictedDualMap_injective [LieRing.IsNilpotent H]
    (hM : WeightSemisimple K H M) (f : M →ₗ⁅K,H⁆ N) (hf : Function.Surjective f) :
    Function.Injective (restrictedDualMap f) := by
  apply (DFinsupp.mapRange_injective _ (fun χ => (weightSpaceMap f χ).dualMap.map_zero)).2
  intro χ
  exact LinearMap.dualMap_injective_of_surjective (weightSpaceMap_surjective hM f hf χ)

/-- An injection induces a surjection of restricted duals (extension of linear functionals). -/
theorem restrictedDualMap_surjective (f : M →ₗ⁅K,H⁆ N) (hf : Function.Injective f) :
    Function.Surjective (restrictedDualMap f) := by
  apply (DFinsupp.mapRange_surjective _ (fun χ => (weightSpaceMap f χ).dualMap.map_zero)).2
  intro χ
  apply LinearMap.dualMap_surjective_of_injective
  intro x y h
  exact Subtype.ext (hf (congrArg Subtype.val h))

/-- The finite-support direct sums inherit the reversed exact sequence. -/
theorem restrictedDualMap_range_eq_ker [LieRing.IsNilpotent H]
    (f : M →ₗ⁅K,H⁆ N) (g : N →ₗ⁅K,H⁆ P)
    (hf : Function.Injective f)
    (hex : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap) :
    LinearMap.range (restrictedDualMap g) = LinearMap.ker (restrictedDualMap f) := by
  unfold restrictedDualMap
  rw [DFinsupp.range_mapRangeLinearMap, DFinsupp.ker_mapRangeLinearMap]
  congr 2
  funext χ
  exact weightDual_range_eq_ker f g hf hex χ

end BGG


