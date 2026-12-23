import BGG.Center.HarishChandra
import BGG.Enveloping.Action
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.Algebra.Bilinear

/-! Exactness of the augmented free left enveloping-algebra complex at degree zero. -/
noncomputable section
namespace BGG.CEAugmentation
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
local notation "U" => UniversalEnvelopingAlgebra R L
local notation "ε" => (Center.augmentation : U →ₐ[R] R)

/-- The free left-module boundary, multiplying the Lie generator on the right. -/
def freeBoundaryOne : (U ⊗[R] L) →ₗ[U] U :=
  (LinearMap.mul'' R U).comp (TensorProduct.AlgebraTensorModule.map LinearMap.id
    (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ U).toLinearMap)

@[simp] theorem freeBoundaryOne_tmul (u : U) (x : L) :
    freeBoundaryOne (u ⊗ₜ[R] x) = u * UniversalEnvelopingAlgebra.ι R x := rfl

theorem augmentation_boundary (c : U ⊗[R] L) : ε (freeBoundaryOne c) = 0 := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp only [freeBoundaryOne_tmul, map_mul, Center.augmentation_iota, mul_zero]
  | add a b ha hb => simp [ha, hb]

/-- Removing the scalar part of any enveloping element gives a boundary. -/
theorem sub_scalar_mem_range (a : U) :
    a - algebraMap R U (ε a) ∈ LinearMap.range freeBoundaryOne := by
  induction a using BGG.enveloping_induction with
  | hscalar r => simp
  | hlie x =>
    refine ⟨1 ⊗ₜ[R] x, ?_⟩
    simp only [freeBoundaryOne_tmul, one_mul, Center.augmentation_iota, map_zero, sub_zero]
  | hadd a b ha hb =>
    simpa only [map_add, add_sub_add_comm] using
      (LinearMap.range freeBoundaryOne).add_mem ha hb
  | hmul a b ha hb =>
    let S := LinearMap.range (freeBoundaryOne (R := R) (L := L))
    have h₁ := S.smul_mem a hb
    have h₂ := S.smul_mem (algebraMap R U (ε b)) ha
    change a * (b - algebraMap R U (ε b)) ∈ S at h₁
    change algebraMap R U (ε b) * (a - algebraMap R U (ε a)) ∈ S at h₂
    have hcomm := (Algebra.commutes (R := R) (A := U) (ε b) a)
    have hsc := (Algebra.commutes (R := R) (A := U) (ε b) (algebraMap R U (ε a)))
    simpa only [map_mul, mul_sub, hcomm, hsc, sub_add_sub_cancel] using S.add_mem h₁ h₂

/-- Exactness at the regular module, comparing both sides as base-ring submodules. -/
theorem range_freeBoundaryOne_eq_ker :
    (LinearMap.range (freeBoundaryOne (R := R) (L := L))).restrictScalars R = LinearMap.ker (Center.augmentation : U →ₐ[R] R).toLinearMap := by
  ext a
  constructor
  · rintro ⟨c, rfl⟩
    exact augmentation_boundary c
  · intro ha
    change ε a = 0 at ha
    simpa [ha] using sub_scalar_mem_range a

theorem augmentation_surjective : Function.Surjective ε :=
  fun r => ⟨algebraMap R U r, by simp⟩

end BGG.CEAugmentation
