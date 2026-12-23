import BGG.Verma.WeakBGGTensorMultiplicity
import BGG.Verma.WeakBGGTerms
import BGG.Verma.TensorIdentityEnveloping
import BGG.Verma.FiniteTensorMultiplicity

noncomputable section
namespace BGG.Verma.WeakBGGTensorVermaFlags
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Lie.BorelExteriorWeights
open scoped TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] WeakBGGTerms.borelModule WeakBGGTerms.borelTower WeakBGGTerms.borelComm
attribute [local instance] simpleLieRingModule simpleLieModule
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 1600000

/-- One actual Verma flag on L(lam) tensor the n-th weak term realizes the full fiber
character and the dot-orbit multiplicities simultaneously. -/
theorem exists_flag (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam) (n : ℕ) :
    let E := SimpleQuotient H Δ lam
    let V := WeakBGGTerms.Fiber H Δ n
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=E) (N:=WeakBGGTerms.Term H Δ n)
    ∃ F : StandardFiltration (A := UniversalEnvelopingAlgebra K L) (Space H Δ)
        (E ⊗[K] WeakBGGTerms.Term H Δ n),
      F.length = finrank K (E ⊗[K] V) ∧
      (∀ μ : H →ₗ[K] K, F.multiplicity μ = weightCharacter (M := V ⊗[K] E) μ) ∧
      ∀ w : (rootSystem H).weylGroup, F.multiplicity (Center.dotAction H Δ w.val lam) =
        if n = RootWords.length (rootSystem H) Δ w then 1 else 0 := by
  classical
  let E := SimpleQuotient H Δ lam
  let V := WeakBGGTerms.Fiber H Δ n
  letI := simpleQuotient_finite_of_dominantIntegral H Δ lam hlam
  obtain ⟨b,χ,hb⟩ := (FiniteRepresentation.weightSemisimple (M := E) H).exists_fin_weightBasis
  let c := exteriorBasis H Δ n
  let J := Fin (finrank K E)
  let I := Set.powersetCard (Fin (finrank K (nNeg H Δ))) n
  let ψ : I × J → H →ₗ[K] K := fun p => exteriorWeight H Δ n p.1 + χ p.2
  have hrev : ∀ μ : H →ₗ[K] K, weightCharacter (M := V ⊗[K] E) μ =
      Nat.card {p : I × J // ψ p = μ} := by
    intro μ
    refine weightCharacter_eq_card_basis (c.tensorProduct b) ψ ?_ μ
    intro p h
    rw [Basis.tensorProduct_apply']
    exact (LieModule.mem_weightSpace _ _).mp
      (tmul_mem_weightSpace (exteriorWeight H Δ n p.1) (χ p.2)
        ((LieModule.mem_weightSpace _ _).mpr (fun k => lie_exteriorBasis H Δ n k p.1))
        ((LieModule.mem_weightSpace _ _).mpr (hb p.2))) h
  letI := TensorIdentity.restrictedModule (E := E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedTower (E := E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedComm (E := E) (bPos H Δ).incl
  letI := tensorEnvelopingModule (K:=K) (L:=bPos H Δ) (M:=E) (N:=V)
  letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=bPos H Δ) (M:=E) (N:=V)
  letI := tensorEnvelopingModule_smulCommClass (K:=K) (L:=bPos H Δ) (M:=E) (N:=V)
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=E) (N:=WeakBGGTerms.Term H Δ n)
  let B : Basis (I × J) K (E ⊗[K] V) := (b.tensorProduct c).reindex (Equiv.prodComm J I)
  have hgen (p : I × J) (h : H) : UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h) • B p =
      ψ p h • B p := by
    obtain ⟨s,j⟩ := p; simp only [B,Basis.reindex_apply,Equiv.prodComm_symm,Equiv.prodComm_apply,Basis.tensorProduct_apply']
    change UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h) •
      (b j ⊗ₜ[K] c s) = (exteriorWeight H Δ n s h + χ j h) • (b j ⊗ₜ[K] c s)
    rw [tensorEnvelopingModule_iota_tmul]
    have hE : UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h) • b j = χ j h • b j := by
      change PBW.envelopingMap (bPos H Δ).incl (UniversalEnvelopingAlgebra.ι K
        (BorelFlag.cartanInclusion H Δ h)) • b j = _
      rw [PBW.envelopingMap_iota]
      exact hb j h
    rw [hE,WeakBGGTerms.cartanGenerator_basis H Δ n h s,
      ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,← add_smul,add_comm]
  letI := lieRingModuleOfEnveloping (k:=K) (g:=bPos H Δ) (M:=E ⊗[K] V)
  letI := lieModuleOfEnveloping (k:=K) (g:=bPos H Δ) (M:=E ⊗[K] V)
  letI := LieRingModule.compLieHom (E ⊗[K] V) (BorelFlag.cartanInclusion H Δ)
  letI := LieModule.compLieHom (E ⊗[K] V) (BorelFlag.cartanInclusion H Δ)
  have hw : BorelFlag.HasEnvelopingWeights H Δ (M := E ⊗[K] V) := weightSemisimple_of_basis B ψ hgen
  have hchar (μ : H →ₗ[K] K) : BorelFlag.cartanCharacter H Δ (E ⊗[K] V) μ =
      weightCharacter (M := V ⊗[K] E) μ := (weightCharacter_eq_card_basis B ψ hgen μ).trans (hrev μ).symm
  obtain ⟨G,hG,hcount⟩ := exists_inducedVermaFiltration_with_multiplicities H Δ hw
  let e := TensorIdentity.equivOfEnveloping (E := E) (V := V) (bPos H Δ).incl
  refine ⟨G.transport e, ?_, ?_, ?_⟩
  · rw [StandardFiltration.transport_length,hG]
  · intro μ
    rw [StandardFiltration.transport_multiplicity,hcount,hchar]
  · intro w
    rw [StandardFiltration.transport_multiplicity,hcount,hchar]
    exact WeakBGGTensorMultiplicity.finrank_dot_tensor_weightSpace H Δ lam hlam w n
end BGG.Verma.WeakBGGTensorVermaFlags
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
