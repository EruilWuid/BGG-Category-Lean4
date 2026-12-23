import BGG.Lie.CEFreeExactness
import BGG.Lie.CEFreeChain

noncomputable section
namespace BGG.CEAugmentation
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [NeZero (2 : K)]
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ε" => (Center.augmentation : U →ₐ[K] K)

local instance freeTrivialModule : Module U K := Module.compHom K (Center.augmentation : U →ₐ[K] K).toRingHom

def freeZeroEquiv : (U ⊗[K] (⋀[K]^0 L)) ≃ₗ[U] U :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl U U)
    (exteriorPower.zeroEquiv K L)).trans (TensorProduct.AlgebraTensorModule.rid K U U)

def freeOneEquiv : (U ⊗[K] (⋀[K]^1 L)) ≃ₗ[U] U ⊗[K] L :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl U U) (exteriorPower.oneEquiv K L)

def freeAugmentation : (U ⊗[K] (⋀[K]^0 L)) →ₗ[U] K :=
  (show U →ₗ[U] K from
    { toFun := ε
      map_add' := (Center.augmentation : U →ₐ[K] K).map_add
      map_smul' := fun a u => (Center.augmentation : U →ₐ[K] K).map_mul a u }).comp freeZeroEquiv.toLinearMap

theorem freeZero_compare :
    (freeZeroEquiv (K := K) (L := L)).toLinearMap.comp (freeBoundaryU 0) =
      freeBoundaryOne.comp freeOneEquiv.toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro u z
  let f := (freeZeroEquiv.toLinearMap.comp (freeBoundaryU (K := K) (L := L) 0)).restrictScalars K
  let g := (freeBoundaryOne.comp (freeOneEquiv (K := K) (L := L)).toLinearMap).restrictScalars K
  have he : f.comp (TensorProduct.mk K U (⋀[K]^1 L) u) =
      g.comp (TensorProduct.mk K U (⋀[K]^1 L) u) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    have h := DFunLike.congr_fun (freeBoundaryU_restrictScalars (K := K) (L := L) 0)
      (u ⊗ₜ[K] exteriorPower.ιMulti K 1 v)
    change freeZeroEquiv (freeBoundaryU 0 (u ⊗ₜ[K] exteriorPower.ιMulti K 1 v)) =
      freeBoundaryOne (freeOneEquiv (u ⊗ₜ[K] exteriorPower.ιMulti K 1 v))
    change freeBoundaryU 0 _ = freeComplexD 0 _ at h
    rw [h, freeComplexD_tmul]
    simp [freeComplexBracket, freeActionWedge_ιMulti, freeOneEquiv, freeZeroEquiv,
      TensorProduct.smul_tmul', exteriorPower.zeroEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti]
  exact DFunLike.congr_fun he z

theorem freeAugmentation_exact :
    Function.Exact (freeBoundaryU (K := K) (L := L) 0) freeAugmentation := by
  intro z
  have he := SetLike.ext_iff.mp (range_freeBoundaryOne_eq_ker (R := K) (L := L)) (freeZeroEquiv z)
  change (∃ w, freeBoundaryOne w = freeZeroEquiv z) ↔ ε (freeZeroEquiv z) = 0 at he
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := he.mpr hz
    refine ⟨freeOneEquiv.symm w, freeZeroEquiv.injective ?_⟩
    exact (DFunLike.congr_fun freeZero_compare _).trans (by simpa using hw)
  · rintro ⟨w,rfl⟩
    apply he.mp
    exact ⟨freeOneEquiv w, (DFunLike.congr_fun freeZero_compare w).symm⟩

theorem freeAugmentation_range_ker :
    LinearMap.range (freeBoundaryU (K := K) (L := L) 0) = LinearMap.ker freeAugmentation :=
  freeAugmentation_exact.linearMap_ker_eq.symm

theorem freeAugmentation_surjective :
    Function.Surjective (freeAugmentation (K := K) (L := L)) :=
  (augmentation_surjective (R := K) (L := L)).comp freeZeroEquiv.surjective

end BGG.CEAugmentation
