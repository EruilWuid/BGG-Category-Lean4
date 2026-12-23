import BGG.Verma.BorelInductionFiltration
import BGG.Verma.TensorIdentity
import BGG.Lie.BorelFlagTensor

/-! Actual Verma flags on tensors with Borel-induced modules. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
open scoped TensorProduct
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
variable {K L E V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup E] [Module K E] [LieRingModule L E] [LieModule K L E]
  [bE : LieRingModule (bPos H Δ) E] [LieModule K (bPos H Δ) E]
  [AddCommGroup V] [Module K V]
  [LieRingModule (bPos H Δ) V] [LieModule K (bPos H Δ) V]

/-- A finite inducing tensor with ordinary Cartan weights gives an actual Verma flag
on the actual diagonal tensor with its induced module. -/
theorem exists_tensorInducedVermaFiltration [Module.Finite K (E ⊗[K] V)]
    (h : ∀ (x : bPos H Δ) (e : E), @Bracket.bracket (bPos H Δ) E bE.toBracket x e = ⁅(x : L),e⁆)
    (hw :
      letI := TensorIdentity.moduleEV (K := K) (B := bPos H Δ) (E := E) (V := V)
      letI := TensorIdentity.towerEV (K := K) (B := bPos H Δ) (E := E) (V := V)
      letI := (envelopingModule_smulCommClass (LieModule.toEnd K (bPos H Δ) (E ⊗[K] V))).symm
      BorelFlag.HasEnvelopingWeights H Δ (M := E ⊗[K] V)) :
    letI := TensorIdentity.moduleV (K := K) (B := bPos H Δ) (V := V)
    letI := TensorIdentity.moduleTarget (E := E) (V := V) (bPos H Δ).incl
    ∃ F : BGG.StandardFiltration (A := UniversalEnvelopingAlgebra K L) (Space H Δ)
      (E ⊗[K] TensorIdentity.IndV (V := V) (bPos H Δ).incl),
      F.length = Module.finrank K (E ⊗[K] V) := by
  letI := TensorIdentity.moduleV (K := K) (B := bPos H Δ) (V := V)
  letI := TensorIdentity.moduleEV (K := K) (B := bPos H Δ) (E := E) (V := V)
  letI := TensorIdentity.towerEV (K := K) (B := bPos H Δ) (E := E) (V := V)
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K (bPos H Δ) (E ⊗[K] V))).symm
  letI := TensorIdentity.moduleTarget (E := E) (V := V) (bPos H Δ).incl
  obtain ⟨F,hF⟩ := exists_inducedVermaFiltration H Δ hw
  exact ⟨F.transport (TensorIdentity.equiv (bPos H Δ).incl h), hF⟩
/-- It suffices to give ordinary weights of the two finite factors separately;
no filtration and no tensor-weight hypothesis is assumed. -/
theorem exists_tensorInducedVermaFiltration_of_weights
    [Module.Finite K E] [Module.Finite K V]
    (h : ∀ (x : bPos H Δ) (e : E),
      @Bracket.bracket (bPos H Δ) E bE.toBracket x e = ⁅(x : L),e⁆)
    (hE : BorelFlag.HasWeights H Δ (M := E))
    (hV : BorelFlag.HasWeights H Δ (M := V)) :
    letI := TensorIdentity.moduleV (K := K) (B := bPos H Δ) (V := V)
    letI := TensorIdentity.moduleTarget (E := E) (V := V) (bPos H Δ).incl
    ∃ F : BGG.StandardFiltration (A := UniversalEnvelopingAlgebra K L) (Space H Δ)
      (E ⊗[K] TensorIdentity.IndV (V := V) (bPos H Δ).incl),
      F.length = Module.finrank K (E ⊗[K] V) :=
  exists_tensorInducedVermaFiltration H Δ h
    (BorelFlag.HasWeights.tensor_enveloping H Δ hE hV)
end BGG.Verma
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
