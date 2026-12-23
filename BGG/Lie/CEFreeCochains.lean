import BGG.Lie.CEFreeProjectiveResolution

/-! Evaluation on the free coefficient identifies enveloping-linear and ordinary CE cochains. -/
noncomputable section
namespace BGG.CEFreeCochains
open CEAugmentation
open scoped TensorProduct

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

local notation "U" => UniversalEnvelopingAlgebra K L

/-- Extend the value on the exterior fiber by the given enveloping action on the coefficients. -/
def extend {n : ℕ} (f : (⋀[K]^n L) →ₗ[K] M) :
    (U ⊗[K] (⋀[K]^n L)) →ₗ[U] M :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton U _ f)

@[simp] theorem extend_tmul {n : ℕ} (f : (⋀[K]^n L) →ₗ[K] M) (a : U) (v : ⋀[K]^n L) :
    extend f (a ⊗ₜ[K] v) = a • f v := by
  rw [extend, TensorProduct.AlgebraTensorModule.lift_tmul]
  rfl

/-- Evaluation at the unit coefficient recovers every cochain on the exterior fiber. -/
def cochainEquiv (n : ℕ) : ((U ⊗[K] (⋀[K]^n L)) →ₗ[U] M) ≃ₗ[K] ((⋀[K]^n L) →ₗ[K] M) where
  toFun f := (f.restrictScalars K).comp (TensorProduct.mk K U (⋀[K]^n L) 1)
  invFun := extend
  left_inv f := by
    apply LinearMap.restrictScalars_injective K
    apply TensorProduct.ext'
    intro a v
    change extend ((f.restrictScalars K).comp (TensorProduct.mk K U (⋀[K]^n L) 1)) (a ⊗ₜ[K] v) =
      f (a ⊗ₜ[K] v)
    rw [extend_tmul]
    change a • f ((1 : U) ⊗ₜ[K] v) = f (a ⊗ₜ[K] v)
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  right_inv f := by
    apply LinearMap.ext
    intro v
    change extend f ((1 : U) ⊗ₜ[K] v) = f v
    rw [extend_tmul, one_smul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [NeZero (2 : K)]

/-- The CE coboundary is precomposition by the actual free boundary under evaluation. -/
def differential (n : ℕ) (f : (⋀[K]^n L) →ₗ[K] M) : (⋀[K]^(n+1) L) →ₗ[K] M :=
  cochainEquiv (n+1) ((extend f).comp (freeBoundaryU n))

theorem extend_differential (n : ℕ) (f : (⋀[K]^n L) →ₗ[K] M) :
    extend (differential n f) = (extend f).comp (freeBoundaryU n) :=
  (cochainEquiv (n+1)).symm_apply_apply _

theorem differential_squared (n : ℕ) (f : (⋀[K]^n L) →ₗ[K] M) :
    differential (n+1) (differential n f) = 0 := by
  unfold differential at ⊢
  change cochainEquiv (n+2)
    ((extend (differential n f)).comp (freeBoundaryU (n+1))) = 0
  rw [extend_differential, LinearMap.comp_assoc, freeBoundaryU_squared, LinearMap.comp_zero, map_zero]

end BGG.CEFreeCochains
