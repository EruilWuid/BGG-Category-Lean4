import BGG.Verma.TensorVermaFiltration
import BGG.Lie.FiniteRepresentationBorel

/-! Verma flags for arbitrary finite-dimensional tensor factors over an
algebraically closed field. Ordinary Cartan weights are not a hypothesis. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
open scoped TensorProduct
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

theorem exists_inducedVermaFiltration_of_isAlgClosed
    {V : Type*} [AddCommGroup V] [Module K V]
    [Module (UniversalEnvelopingAlgebra K (bPos H Δ)) V]
    [IsScalarTower K (UniversalEnvelopingAlgebra K (bPos H Δ)) V]
    [Module.Finite K V] :
    ∃ F : BGG.StandardFiltration (A := UniversalEnvelopingAlgebra K L) (Space H Δ)
      (Induction.Space (V := V) (PBW.envelopingMap (bPos H Δ).incl)),
      F.length = Module.finrank K V := by
  obtain ⟨F⟩ := BorelFlag.exists_standardFiltration_of_isAlgClosed H Δ (M := V)
  refine ⟨induceBorelFiltration H Δ F, ?_⟩
  rw [induceBorelFiltration_length]
  apply F.length_eq_finrank_of_one_dimensional
  intro μ
  change Module.finrank K K = 1
  exact Module.finrank_self K

variable {E : Type*} [AddCommGroup E] [Module K E]
  [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E] [Module.Finite K E]

/-- Every finite-dimensional factor yields an actual Verma flag on its actual
diagonal tensor product with Verma. This assertion does not identify ordinary
weight multiplicities and does not assume ordinary weight semisimplicity. -/
theorem exists_tensorVermaFiltration_of_isAlgClosed (lam : H →ₗ[K] K) :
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
  obtain ⟨F,hF⟩ := exists_inducedVermaFiltration_of_isAlgClosed H Δ
    (V := E ⊗[K] BorelFlag.CharacterSpace H Δ lam)
  let e := (TensorIdentity.equivOfEnveloping (E := E)
    (V := BorelFlag.CharacterSpace H Δ lam) (bPos H Δ).incl).trans
      (tensorEnvelopingEquiv (LinearEquiv.refl (UniversalEnvelopingAlgebra K L) E)
        (inducedCharacterEquiv H Δ lam))
  refine ⟨F.transport e, ?_⟩
  rw [BGG.StandardFiltration.transport_length, hF]
  change Module.finrank K (E ⊗[K] K) = Module.finrank K E
  exact (TensorProduct.rid K E).finrank_eq
end BGG.Verma
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
