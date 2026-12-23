import BGG.Verma.WeakBGGTensoredChain
import BGG.Verma.WeakBGGTermCategoryO
import BGG.Verma.WeakBGGTensorVermaFlags
import BGG.CategoryO.CentralProjectionFullFlag
import BGG.Center.SimpleCharacter

noncomputable section
namespace BGG.Verma.WeakBGGRegularResolution
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Center CategoryTheory
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] WeakBGGTerms.borelModule WeakBGGTerms.borelTower WeakBGGTerms.borelComm
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "E" => SimpleQuotient H Δ lam
set_option maxHeartbeats 1600000

local instance (priority := high) termModule (n : ℕ) : Module U (E ⊗[K] WeakBGGTerms.Term H Δ n) :=
  tensorEnvelopingModule (K := K) (L := L)
local instance (priority := high) termSMul (n : ℕ) : SMul U (E ⊗[K] WeakBGGTerms.Term H Δ n) :=
  (termModule H Δ lam n).toDistribMulAction.toDistribSMul.toSMul
local instance termTower (n : ℕ) : IsScalarTower K U (E ⊗[K] WeakBGGTerms.Term H Δ n) :=
  tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := E) (N := WeakBGGTerms.Term H Δ n)
local instance termComm (n : ℕ) : SMulCommClass U K (E ⊗[K] WeakBGGTerms.Term H Δ n) :=
  tensorEnvelopingModule_smulCommClass (K := K) (L := L) (M := E) (N := WeakBGGTerms.Term H Δ n)

abbrev character : Subalgebra.center K U → K := centralCharacter H Δ lam

abbrev Term (n : ℕ) := generalizedCentralSpace
  (M := E ⊗[K] WeakBGGTerms.Term H Δ n) (character H Δ lam)

theorem term_mem (hlam : DominantIntegral H Δ lam) (n : ℕ) :
    IsInCategoryO K L H (nPos H Δ) (E ⊗[K] WeakBGGTerms.Term H Δ n) := by
  letI := simpleQuotient_finite_of_dominantIntegral H Δ lam hlam
  exact IsInCategoryO.tensor_finite_weight H (nPos H Δ)
    (simpleQuotient_isInCategoryO H Δ lam).2.1 (WeakBGGTermCategoryO.term_mem H Δ n)

def differential (n : ℕ) : Term H Δ lam (n+1) →ₗ[U] Term H Δ lam n :=
  CentralProjectionExact.restrictMap (WeakBGGTensoredChain.differential H Δ E n) (character H Δ lam)

theorem exact_succ (hlam : DominantIntegral H Δ lam) (n : ℕ) :
    Function.Exact (differential H Δ lam (n+1)) (differential H Δ lam n) :=
  CentralProjectionExact.restrict_exact H Δ (term_mem H Δ lam hlam (n+2))
    (term_mem H Δ lam hlam (n+1)) _ _ (WeakBGGTensoredChain.exact_succ H Δ E n) _

theorem squared (hlam : DominantIntegral H Δ lam) (n : ℕ) :
    (differential H Δ lam n).comp (differential H Δ lam (n+1)) = 0 :=
  (exact_succ H Δ lam hlam n).linearMap_comp_eq_zero

def augmentation : Term H Δ lam 0 →ₗ[U] E :=
  (WeakBGGTensoredChain.augmentationToModule H Δ E).comp (Term H Δ lam 0).subtype

theorem exact_zero (hlam : DominantIntegral H Δ lam) :
    Function.Exact (differential H Δ lam 0) (augmentation H Δ lam) := by
  have he := CentralProjectionExact.restrict_exact H Δ (term_mem H Δ lam hlam 1)
    (term_mem H Δ lam hlam 0) _ _ (WeakBGGTensoredChain.exact_zero_toModule H Δ E) (character H Δ lam)
  intro x
  constructor
  · intro hx
    exact (he x).mp (Subtype.ext hx)
  · intro hx
    exact congrArg Subtype.val ((he x).mpr hx)

theorem endpoint_mem (y : E) : y ∈ generalizedCentralSpace (M := E) (character H Δ lam) := by
  change y ∈ (⨅ z, (centralAction (M := E) z).maxGenEigenspace
    (centralCharacter H Δ lam z) : Submodule K E)
  rw [Submodule.mem_iInf]
  intro z
  exact Module.End.eigenspace_le_maxGenEigenspace
    (Module.End.mem_eigenspace_iff.mpr (central_smul_simpleQuotient H Δ lam z y))

theorem augmentation_surjective (hlam : DominantIntegral H Δ lam) :
    Function.Surjective (augmentation H Δ lam) := by
  intro y
  obtain ⟨x,hx⟩ := CentralProjectionExact.restrict_surjective H Δ (term_mem H Δ lam hlam 0)
    (simpleQuotient_isInCategoryO H Δ lam) _ (WeakBGGTensoredChain.augmentationToModule_surjective H Δ E)
    (character H Δ lam) ⟨y,endpoint_mem H Δ lam y⟩
  exact ⟨x,congrArg Subtype.val hx⟩

def termCat (n : ℕ) : ModuleCat U := ModuleCat.of U (Term H Δ lam n)

def differentialHom (n : ℕ) : termCat H Δ lam (n+1) ⟶ termCat H Δ lam n :=
  ModuleCat.ofHom (differential H Δ lam n)

theorem differentialHom_squared (hlam : DominantIntegral H Δ lam) (n : ℕ) :
    differentialHom H Δ lam (n+1) ≫ differentialHom H Δ lam n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact LinearMap.congr_fun (squared H Δ lam hlam n) z

def chain (hlam : DominantIntegral H Δ lam) : ChainComplex (ModuleCat U) ℕ :=
  ChainComplex.of (termCat H Δ lam) (differentialHom H Δ lam)
    (differentialHom_squared H Δ lam hlam)
end BGG.Verma.WeakBGGRegularResolution

