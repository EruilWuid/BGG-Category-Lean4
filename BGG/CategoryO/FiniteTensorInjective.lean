import BGG.CategoryO.AntidominantTensorInjective
import BGG.CategoryO.TranslationAdjunction
import BGG.Enveloping.TensorCommutor

/-! The projective and injective tensor assertions in §3.8, in either order. -/
noncomputable section
namespace BGG.FiniteTensorInjective
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
open CategoryO TranslationFunctors
open scoped TensorProduct
attribute [-instance] LinearMap.instSMul LinearMap.instDistribMulAction
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
attribute [local instance] TensorCategoryAdjunction.dualModule TensorCategoryAdjunction.dualTower
  TensorCategoryAdjunction.dualComm

variable (E : Type u) [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) E] [SMulCommClass (UniversalEnvelopingAlgebra K L) K E] [Module.Finite K E]

/-- Ordinary double duality for the full enveloping action. -/
def ordinaryBidual : E ≃ₗ[U] Module.Dual K (Module.Dual K E) := by
  let e := Module.evalEquiv K E
  refine LinearEquiv.ofBijective (Induction.linearOfIota e.toLinearMap (fun x m => ?_)) e.bijective
  apply LinearMap.ext
  intro φ
  change φ (UniversalEnvelopingAlgebra.ι K x • m) =
    (UniversalEnvelopingAlgebra.ι K x • e m) φ
  rw [Contragredient.iota_apply]
  change _ = -(UniversalEnvelopingAlgebra.ι K x • φ) m
  rw [Contragredient.iota_apply, neg_neg]

/-- Tensoring with an arbitrary finite-dimensional module preserves injectivity. -/
theorem tensor_injective (Q : CategoryO.{u,u,u} K L H (nPos H Δ)) (hQ : Injective Q) :
    Injective ((tensorFunctor H Δ E).obj Q) := by
  let e := TranslationAdjunction.tensorIsoOfEquiv H Δ (ordinaryBidual (K := K) (L := L) E)
  exact Injective.of_iso (e.app Q).symm
    (AntidominantTensorInjective.dualTensor_injective H Δ (Module.Dual K E) Q hQ)

/-- The same tensor product in the order used in the book. -/
def rightTensor (X : CategoryO.{u,u,u} K L H (nPos H Δ)) :
    CategoryO.{u,u,u} K L H (nPos H Δ) := by
  letI := tensorEnvelopingModule (K := K) (L := L) (M := X.obj) (N := E)
  refine ⟨ModuleCat.of U (X.obj ⊗[K] E), ?_⟩
  exact (categoryOProperty K L H (nPos H Δ)).prop_of_iso
    (X := ((tensorFunctor H Δ E).obj X).obj)
    (tensorEnvelopingCommutor (K := K) (L := L) (M := E) (N := X.obj)).toModuleIso
    ((tensorFunctor H Δ E).obj X).property

def flipIso (X : CategoryO.{u,u,u} K L H (nPos H Δ)) :
    (tensorFunctor H Δ E).obj X ≅ rightTensor H Δ E X :=
  ObjectProperty.isoMk _
    (tensorEnvelopingCommutor (K := K) (L := L) (M := E) (N := X.obj)).toModuleIso

theorem rightTensor_injective (Q : CategoryO.{u,u,u} K L H (nPos H Δ)) (hQ : Injective Q) :
    Injective (rightTensor H Δ E Q) :=
  Injective.of_iso (flipIso H Δ E Q) (tensor_injective H Δ E Q hQ)

theorem rightTensor_projective (P : CategoryO.{u,u,u} K L H (nPos H Δ)) (hP : Projective P) :
    Projective (rightTensor H Δ E P) :=
  Projective.of_iso (flipIso H Δ E P)
    (AntidominantTensorInjective.tensor_projective H Δ E P hP)

end BGG.FiniteTensorInjective
