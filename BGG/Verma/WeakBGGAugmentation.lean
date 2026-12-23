import BGG.Verma.WeakBGGBoundaryOne
import BGG.Lie.CEAugmentation

noncomputable section
namespace BGG.Verma.WeakBGGAugmentation
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling WeakBGGBoundaryOne
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ε" => (Center.augmentation : U →ₐ[K] K)
attribute [local instance] WeakBGGBoundaryOne.quotientModule WeakBGGBoundaryOne.quotientTower

local instance trivialModule : Module U K := Module.compHom K (Center.augmentation : U →ₐ[K] K).toRingHom
local instance trivialTower : IsScalarTower K U K where
  smul_assoc r a k := by
    change ε (r • a) * k = r * (ε a * k)
    rw [map_smul, smul_eq_mul, mul_assoc]

def augmentation : Space H Δ 0 →ₗ[U] K :=
  HighestWeightQuotient.lift H (nPos H Δ) 0 (v := (1 : K)) (by
    constructor <;> intro x <;> change ε (UniversalEnvelopingAlgebra.ι K (x : L)) * 1 = _
    · rw [Center.augmentation_iota]; simp
    · rw [Center.augmentation_iota]; simp)

@[simp] theorem augmentation_generator : augmentation H Δ (generator H Δ 0) = 1 :=
  HighestWeightQuotient.lift_generator _ _ _ _

theorem augmentation_cyclic (a : U) :
    augmentation H Δ (a • generator H Δ 0) = ε a := by
  rw [map_smul, augmentation_generator]
  exact mul_one (ε a)

theorem augmentation_surjective : Function.Surjective (augmentation H Δ) := by
  intro k
  exact ⟨algebraMap K U k • generator H Δ 0, by rw [augmentation_cyclic]; simp⟩

theorem augmentation_boundary : (augmentation H Δ).comp (boundary H Δ) = 0 := by
  apply Induction.hom_ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    change augmentation H Δ (boundary H Δ (Induction.tensor _ 1
      (BGG.Lie.BorelQuotient.quotientMap H Δ x))) = 0
    rw [boundary_tensor, one_smul, augmentation_cyclic, Center.augmentation_iota]

theorem freeBoundary_mem (t : TensorProduct K U L) :
    CEAugmentation.freeBoundaryOne t • generator H Δ 0 ∈ LinearMap.range (boundary H Δ) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    refine ⟨Induction.tensor _ a (BGG.Lie.BorelQuotient.quotientMap H Δ x), ?_⟩
    rw [boundary_tensor, CEAugmentation.freeBoundaryOne_tmul, mul_smul]
  | add u v hu hv =>
    rw [map_add, add_smul]
    exact (LinearMap.range (boundary H Δ)).add_mem hu hv

theorem range_boundary_eq_ker : LinearMap.range (boundary H Δ) = LinearMap.ker (augmentation H Δ) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact DFunLike.congr_fun (augmentation_boundary H Δ) c
  · intro v hv
    obtain ⟨a, ha⟩ := RelationQuotient.exists_smul_generator
      (highestWeightRelations H (nPos H Δ) (0 : H →ₗ[K] K)) v
    change a • generator H Δ 0 = v at ha
    rw [← ha] at hv ⊢
    change augmentation H Δ (a • generator H Δ 0) = 0 at hv
    rw [augmentation_cyclic] at hv
    have hr := CEAugmentation.sub_scalar_mem_range a
    rw [hv, map_zero, sub_zero] at hr
    obtain ⟨t, rfl⟩ := hr
    exact freeBoundary_mem H Δ t

end BGG.Verma.WeakBGGAugmentation
