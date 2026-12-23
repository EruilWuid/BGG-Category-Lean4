import BGG.Lie.BorelFlagCharacter
import BGG.Weight.Tensor
import BGG.Enveloping.TensorAction

/-! Ordinary Cartan weights for diagonal tensor products of Borel weight modules. -/
noncomputable section
namespace BGG.BorelFlag
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
open scoped TensorProduct
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
variable {K L E V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup E] [Module K E] [LieRingModule (bPos H Δ) E] [LieModule K (bPos H Δ) E]
  [AddCommGroup V] [Module K V] [LieRingModule (bPos H Δ) V] [LieModule K (bPos H Δ) V]

/-- Restricting the diagonal Borel action gives the diagonal Cartan action. -/
theorem HasWeights.tensor (hE : HasWeights H Δ (M := E))
    (hV : HasWeights H Δ (M := V)) :
    HasWeights H Δ (M := E ⊗[K] V) := by
  letI := LieRingModule.compLieHom E (cartanInclusion H Δ)
  letI := LieModule.compLieHom E (cartanInclusion H Δ)
  letI := LieRingModule.compLieHom V (cartanInclusion H Δ)
  letI := LieModule.compLieHom V (cartanInclusion H Δ)
  exact WeightSemisimple.tensor hE hV

/-- Extending the actual diagonal Borel action to U(b) preserves the same weights. -/
theorem HasWeights.tensor_enveloping (hE : HasWeights H Δ (M := E))
    (hV : HasWeights H Δ (M := V)) :
    letI := envelopingModule (LieModule.toEnd K (bPos H Δ) (E ⊗[K] V))
    letI := envelopingModule_isScalarTower (LieModule.toEnd K (bPos H Δ) (E ⊗[K] V))
    letI := (envelopingModule_smulCommClass (LieModule.toEnd K (bPos H Δ) (E ⊗[K] V))).symm
    HasEnvelopingWeights H Δ (M := E ⊗[K] V) := by
  have ht := hE.tensor H Δ hV
  unfold HasEnvelopingWeights
  convert ht using 1
  congr 1
  exact envelopingModule_toEnd_restrict

end BGG.BorelFlag
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction