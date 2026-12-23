import BGG.Verma.WeakBGGRelativeExactness
import BGG.Enveloping.TensorExact

noncomputable section
namespace BGG.Verma.WeakBGGTensoredChain
open CategoryTheory LieAlgebra.IsKilling
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] WeakBGGTerms.borelModule WeakBGGTerms.borelTower
  WeakBGGAugmentation.trivialModule WeakBGGAugmentation.trivialTower
attribute [local instance] WeakBGGTerms.borelComm
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
-- The Lie algebra acts diagonally on each tensor term.
variable (E : Type*) [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E] [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]

local instance trivialComm : SMulCommClass (UniversalEnvelopingAlgebra K L) K K where
  smul_comm u c k := by
    change Center.augmentation u * (c * k) = c * (Center.augmentation u * k)
    ring

local instance termAction (n : ℕ) : Module (UniversalEnvelopingAlgebra K L) (E ⊗[K] WeakBGGTerms.Term H Δ n) := tensorEnvelopingModule (K := K) (L := L)
local instance endpointAction : Module (UniversalEnvelopingAlgebra K L) (E ⊗[K] K) := tensorEnvelopingModule (K := K) (L := L)

def differential (n : ℕ) :=
  tensorEnvelopingMap (K := K) (L := L) (M := E) (P := E) (N := WeakBGGTerms.Term H Δ (n+1)) (Q := WeakBGGTerms.Term H Δ n) (LinearMap.id (M := E)) (WeakBGGRelativeBoundary.differential H Δ n)

def augmentation :=
  tensorEnvelopingMap (LinearMap.id (R := (UniversalEnvelopingAlgebra K L)) (M := E)) (WeakBGGExteriorZero.augmentation H Δ)

theorem exact_succ (n : ℕ) :
    Function.Exact (differential H Δ E (n+1)) (differential H Δ E n) :=
  tensorEnvelopingMap_exact_left _ _ (WeakBGGRelativeChain.exact_at_succ H Δ n)

theorem exact_zero : Function.Exact (differential H Δ E 0) (augmentation H Δ E) :=
  tensorEnvelopingMap_exact_left _ _
    (LinearMap.exact_iff.mpr (WeakBGGRelativeChain.exact_at_zero H Δ).symm)

theorem augmentation_surjective : Function.Surjective (augmentation H Δ E) :=
  tensorEnvelopingMap_surjective_left _ (WeakBGGExteriorZero.augmentation_surjective H Δ)

theorem squared (n : ℕ) : (differential H Δ E n).comp (differential H Δ E (n+1)) = 0 :=
  (exact_succ H Δ E n).linearMap_comp_eq_zero

def chain : ChainComplex (ModuleCat (UniversalEnvelopingAlgebra K L)) ℕ :=
  ChainComplex.of (fun n => letI := tensorEnvelopingModule (K := K) (L := L) (M := E) (N := WeakBGGTerms.Term H Δ n); ModuleCat.of (UniversalEnvelopingAlgebra K L) (E ⊗[K] WeakBGGTerms.Term H Δ n))
    (fun n => ModuleCat.ofHom (differential H Δ E n))
    (fun n => ModuleCat.hom_ext (squared H Δ E n))

attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction in
def trivialRightUnit : letI := tensorEnvelopingModule (K := K) (L := L) (M := E) (N := K); (E ⊗[K] K) ≃ₗ[(UniversalEnvelopingAlgebra K L)] E := by
  letI := tensorEnvelopingModule (K := K) (L := L) (M := E) (N := K)
  letI := tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := E) (N := K)
  let e := TensorProduct.rid K E
  apply LinearEquiv.ofBijective (Induction.linearOfIota e.toLinearMap ?_) e.bijective
  intro x t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  | tmul a c =>
    rw [tensorEnvelopingModule_iota_tmul]
    have h : (UniversalEnvelopingAlgebra.ι K x) • c = 0 := by
      change Center.augmentation (UniversalEnvelopingAlgebra.ι K x) * c = 0
      rw [Center.augmentation_iota, zero_mul]
    rw [map_add]
    change c • ((UniversalEnvelopingAlgebra.ι K x) • a) +
      (((UniversalEnvelopingAlgebra.ι K x) • c) : K) • a = (UniversalEnvelopingAlgebra.ι K x) • c • a
    rw [h, zero_smul, add_zero]
    exact (smul_comm (UniversalEnvelopingAlgebra.ι K x) c a).symm

def augmentationToModule := (trivialRightUnit (K := K) (L := L) E).toLinearMap.comp (augmentation H Δ E)

theorem exact_zero_toModule : Function.Exact (differential H Δ E 0) (augmentationToModule H Δ E) :=
  (trivialRightUnit (K := K) (L := L) E).injective.comp_exact_iff_exact.mpr (exact_zero H Δ E)

theorem augmentationToModule_surjective : Function.Surjective (augmentationToModule H Δ E) :=
  (trivialRightUnit (K := K) (L := L) E).surjective.comp (augmentation_surjective H Δ E)

end BGG.Verma.WeakBGGTensoredChain

