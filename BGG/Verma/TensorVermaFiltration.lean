import BGG.Verma.TensorIdentityEnveloping
import BGG.Verma.BorelInductionFiltration
import BGG.Enveloping.TensorEquiv
import BGG.Lie.BorelFlagTwist

/-! Actual finite Verma flags on actual tensor products with Verma modules. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
open scoped TensorProduct
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
variable {K L E : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E] [Module.Finite K E]

/-- Verma tensor flags constructed from ordinary weights of the finite inducing tensor.
The actual tensor action and the actual Verma modules are retained. -/
theorem exists_tensorVermaFiltration_of_twistedWeights (lam : H →ₗ[K] K)
    (hw :
      letI := TensorIdentity.restrictedModule (E := E) (bPos H Δ).incl
      letI := TensorIdentity.restrictedTower (E := E) (bPos H Δ).incl
      letI := TensorIdentity.restrictedComm (E := E) (bPos H Δ).incl
      letI := tensorEnvelopingModule (K := K) (L := bPos H Δ) (M := E)
        (N := BorelFlag.CharacterSpace H Δ lam)
      letI := tensorEnvelopingModule_isScalarTower (K := K) (L := bPos H Δ) (M := E)
        (N := BorelFlag.CharacterSpace H Δ lam)
      letI := tensorEnvelopingModule_smulCommClass (K := K) (L := bPos H Δ) (M := E)
        (N := BorelFlag.CharacterSpace H Δ lam)
      BorelFlag.HasEnvelopingWeights H Δ (M := E ⊗[K] BorelFlag.CharacterSpace H Δ lam)) :
    letI := tensorEnvelopingModule (K := K) (L := L) (M := E) (N := Space H Δ lam)
    ∃ F : BGG.StandardFiltration (A := UniversalEnvelopingAlgebra K L) (Space H Δ)
      (E ⊗[K] Space H Δ lam), F.length = Module.finrank K E := by
  letI := TensorIdentity.restrictedModule (E := E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedTower (E := E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedComm (E := E) (bPos H Δ).incl
  letI := tensorEnvelopingModule (K := K) (L := bPos H Δ) (M := E)
    (N := BorelFlag.CharacterSpace H Δ lam)
  letI := tensorEnvelopingModule_isScalarTower (K := K) (L := bPos H Δ) (M := E)
    (N := BorelFlag.CharacterSpace H Δ lam)
  letI := tensorEnvelopingModule_smulCommClass (K := K) (L := bPos H Δ) (M := E)
    (N := BorelFlag.CharacterSpace H Δ lam)
  letI := tensorEnvelopingModule (K := K) (L := L) (M := E) (N := Space H Δ lam)
  obtain ⟨F,hF⟩ := exists_inducedVermaFiltration H Δ hw
  let e := (TensorIdentity.equivOfEnveloping (E := E)
    (V := BorelFlag.CharacterSpace H Δ lam) (bPos H Δ).incl).trans
      (tensorEnvelopingEquiv (LinearEquiv.refl (UniversalEnvelopingAlgebra K L) E)
        (inducedCharacterEquiv H Δ lam))
  refine ⟨F.transport e, ?_⟩
  rw [BGG.StandardFiltration.transport_length, hF]
  change Module.finrank K (E ⊗[K] K) = Module.finrank K E
  exact (TensorProduct.rid K E).finrank_eq
/-- An actual finite ordinary-weight factor tensor a Verma module has an actual
Verma filtration. Its factors have precisely the shifted weight multiplicities. -/
theorem exists_tensorVermaFiltration (lam : H →ₗ[K] K)
    (hE :
      letI := TensorIdentity.restrictedModule (E := E) (bPos H Δ).incl
      letI := TensorIdentity.restrictedTower (E := E) (bPos H Δ).incl
      letI := TensorIdentity.restrictedComm (E := E) (bPos H Δ).incl
      BorelFlag.HasEnvelopingWeights H Δ (M := E)) :
    letI := TensorIdentity.restrictedModule (E := E) (bPos H Δ).incl
    letI := TensorIdentity.restrictedTower (E := E) (bPos H Δ).incl
    letI := TensorIdentity.restrictedComm (E := E) (bPos H Δ).incl
    letI := tensorEnvelopingModule (K := K) (L := L) (M := E) (N := Space H Δ lam)
    ∃ F : BGG.StandardFiltration (A := UniversalEnvelopingAlgebra K L) (Space H Δ)
      (E ⊗[K] Space H Δ lam),
      F.length = Module.finrank K E ∧
      ∀ μ, F.multiplicity μ = BorelFlag.cartanCharacter H Δ E (μ - lam) := by
  letI := TensorIdentity.restrictedModule (E := E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedTower (E := E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedComm (E := E) (bPos H Δ).incl
  letI := tensorEnvelopingModule (K := K) (L := bPos H Δ) (M := E)
    (N := BorelFlag.CharacterSpace H Δ lam)
  letI := tensorEnvelopingModule_isScalarTower (K := K) (L := bPos H Δ) (M := E)
    (N := BorelFlag.CharacterSpace H Δ lam)
  letI := tensorEnvelopingModule_smulCommClass (K := K) (L := bPos H Δ) (M := E)
    (N := BorelFlag.CharacterSpace H Δ lam)
  letI := tensorEnvelopingModule (K := K) (L := L) (M := E) (N := Space H Δ lam)
  have hw := BorelFlag.twist_hasWeights H Δ lam hE
  obtain ⟨F,hF,hcount⟩ := exists_inducedVermaFiltration_with_multiplicities H Δ hw
  let e := (TensorIdentity.equivOfEnveloping (E := E)
    (V := BorelFlag.CharacterSpace H Δ lam) (bPos H Δ).incl).trans
      (tensorEnvelopingEquiv (LinearEquiv.refl (UniversalEnvelopingAlgebra K L) E)
        (inducedCharacterEquiv H Δ lam))
  refine ⟨F.transport e, ?_, ?_⟩
  · rw [BGG.StandardFiltration.transport_length, hF]
    exact BorelFlag.twist_finrank H Δ lam
  · intro μ
    rw [BGG.StandardFiltration.transport_multiplicity, hcount μ]
    exact BorelFlag.twist_cartanCharacter H Δ lam μ hE
end BGG.Verma
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction