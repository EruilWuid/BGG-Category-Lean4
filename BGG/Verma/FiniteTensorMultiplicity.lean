import BGG.Verma.FiniteTensorVermaFiltration
import BGG.Lie.FiniteRepresentationCartan

/-! Full shifted-weight multiplicities for arbitrary finite tensor factors. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
open scoped TensorProduct
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
variable {K L E : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E] [Module.Finite K E]

/-- An arbitrary finite representation has ordinary weights after actual Borel restriction. -/
theorem finite_hasBorelWeights :
    letI := TensorIdentity.restrictedModule (E:=E) (bPos H Δ).incl
    letI := TensorIdentity.restrictedTower (E:=E) (bPos H Δ).incl
    letI := TensorIdentity.restrictedComm (E:=E) (bPos H Δ).incl
    BorelFlag.HasEnvelopingWeights H Δ (M:=E) := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  letI := TensorIdentity.restrictedModule (E:=E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedTower (E:=E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedComm (E:=E) (bPos H Δ).incl
  have he :
      (letI := lieRingModuleOfEnveloping (k:=K) (g:=bPos H Δ) (M:=E)
       LieRingModule.compLieHom E (BorelFlag.cartanInclusion H Δ)) =
      LieRingModule.compLieHom E H.incl := by
    apply lieRingModule_eq_of_bracket
    intro h e
    change PBW.envelopingMap (bPos H Δ).incl
      (UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h)) • e =
      UniversalEnvelopingAlgebra.ι K (h:L) • e
    rw [PBW.envelopingMap_iota]
    rfl
  unfold BorelFlag.HasEnvelopingWeights BorelFlag.HasWeights
  convert FiniteRepresentation.weightSemisimple (M:=E) H using 1
  congr 1

/-- Humphreys 3.6 with no ordinary-weight hypothesis on the finite factor. -/
theorem exists_finite_tensorVermaFiltration_with_multiplicities (lam : H →ₗ[K] K) :
    letI := TensorIdentity.restrictedModule (E:=E) (bPos H Δ).incl
    letI := TensorIdentity.restrictedTower (E:=E) (bPos H Δ).incl
    letI := TensorIdentity.restrictedComm (E:=E) (bPos H Δ).incl
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=E) (N:=Space H Δ lam)
    ∃ F : BGG.StandardFiltration (A:=UniversalEnvelopingAlgebra K L) (Space H Δ)
      (E ⊗[K] Space H Δ lam), F.length = Module.finrank K E ∧
      ∀ μ, F.multiplicity μ = BorelFlag.cartanCharacter H Δ E (μ-lam) :=
  exists_tensorVermaFiltration H Δ lam (finite_hasBorelWeights H Δ)
end BGG.Verma
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction


