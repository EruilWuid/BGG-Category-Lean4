import BGG.Lie.BorelFlagTensor
import BGG.Weight.TensorCharacter

/-! Tensoring a finite Borel weight module by an actual one-dimensional character shifts weights. -/
noncomputable section
open Classical
namespace BGG.BorelFlag
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
open scoped TensorProduct
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
private theorem weightCharacter_eq_action {k h X : Type*} [Field k] [LieRing h]
    [LieAlgebra k h] [AddCommGroup X] [Module k X]
    (a b : LieRingModule h X)
    (ma : @LieModule k h X _ _ _ _ _ a) (mb : @LieModule k h X _ _ _ _ _ b)
    (hab : a = b) (χ : h →ₗ[k] k) :
    @weightCharacter k h X _ _ _ _ _ a ma χ = @weightCharacter k h X _ _ _ _ _ b mb χ := by
  cases hab
  rfl
variable {K L E : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup E] [Module K E]
  [Module (UniversalEnvelopingAlgebra K (bPos H Δ)) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (bPos H Δ)) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K (bPos H Δ)) K E]

/-- The actual diagonal tensor module by a Borel character still has ordinary Cartan weights. -/
theorem twist_hasWeights (lam : H →ₗ[K] K) (hE : HasEnvelopingWeights H Δ (M := E)) :
    letI := tensorEnvelopingModule (K := K) (L := bPos H Δ) (M := E) (N := CharacterSpace H Δ lam)
    letI := tensorEnvelopingModule_isScalarTower (K := K) (L := bPos H Δ) (M := E) (N := CharacterSpace H Δ lam)
    letI := tensorEnvelopingModule_smulCommClass (K := K) (L := bPos H Δ) (M := E) (N := CharacterSpace H Δ lam)
    HasEnvelopingWeights H Δ (M := E ⊗[K] CharacterSpace H Δ lam) := by
  let := lieRingModuleOfEnveloping (k := K) (g := bPos H Δ) (M := E)
  let := lieModuleOfEnveloping (k := K) (g := bPos H Δ) (M := E)
  let := lieRingModuleOfEnveloping (k := K) (g := bPos H Δ) (M := CharacterSpace H Δ lam)
  let := lieModuleOfEnveloping (k := K) (g := bPos H Δ) (M := CharacterSpace H Δ lam)
  exact HasWeights.tensor_enveloping H Δ hE (character_hasWeights H Δ lam)

/-- The character twist shifts every ordinary weight by lam, with its full multiplicity. -/
theorem twist_cartanCharacter [Module.Finite K E] (lam μ : H →ₗ[K] K)
    (hE : HasEnvelopingWeights H Δ (M := E)) :
    letI := tensorEnvelopingModule (K := K) (L := bPos H Δ) (M := E) (N := CharacterSpace H Δ lam)
    letI := tensorEnvelopingModule_isScalarTower (K := K) (L := bPos H Δ) (M := E) (N := CharacterSpace H Δ lam)
    letI := tensorEnvelopingModule_smulCommClass (K := K) (L := bPos H Δ) (M := E) (N := CharacterSpace H Δ lam)
    cartanCharacter H Δ (E ⊗[K] CharacterSpace H Δ lam) μ = cartanCharacter H Δ E (μ - lam) := by
  let := lieRingModuleOfEnveloping (k := K) (g := bPos H Δ) (M := E)
  let := lieModuleOfEnveloping (k := K) (g := bPos H Δ) (M := E)
  let := lieRingModuleOfEnveloping (k := K) (g := bPos H Δ) (M := CharacterSpace H Δ lam)
  let := lieModuleOfEnveloping (k := K) (g := bPos H Δ) (M := CharacterSpace H Δ lam)
  let := LieRingModule.compLieHom E (cartanInclusion H Δ)
  let := LieModule.compLieHom E (cartanInclusion H Δ)
  let := LieRingModule.compLieHom (CharacterSpace H Δ lam) (cartanInclusion H Δ)
  let := LieModule.compLieHom (CharacterSpace H Δ lam) (cartanInclusion H Δ)
  suffices ht : weightCharacter (M := E ⊗[K] CharacterSpace H Δ lam) μ =
      weightCharacter (M := E) (μ - lam) by
    apply Eq.trans _ ht
    apply weightCharacter_eq_action
    apply lieRingModule_eq_of_bracket
    intro h t
    exact envelopingModule_ι_smul
      (LieModule.toEnd K (bPos H Δ) (E ⊗[K] CharacterSpace H Δ lam))
      (cartanInclusion H Δ h) t
  obtain ⟨b, χ, hb⟩ := WeightSemisimple.exists_fin_weightBasis hE
  let c : Module.Basis Unit K (CharacterSpace H Δ lam) := Module.Basis.singleton Unit K
  have hc : ∀ i h, ⁅h, c i⁆ = lam h • c i := fun i h => character_lie H Δ lam h (c i)
  have ht := weightCharacter_tensor_of_weightBases b c χ (fun _ => lam) hb hc
    (fun _ => inferInstance) μ
  have hchar (ν : H →ₗ[K] K) : weightCharacter (M := CharacterSpace H Δ lam) ν =
      if lam = ν then 1 else 0 := cartanCharacter_character H Δ lam ν
  rw [ht, weightCharacter_eq_card_basis b χ hb (μ - lam)]
  simp_rw [hchar]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [eq_sub_iff_add_eq, add_comm, Finset.sum_boole]

/-- Tensoring by the canonical character preserves the total finite dimension. -/
theorem twist_finrank (lam : H →ₗ[K] K) :
    Module.finrank K (E ⊗[K] CharacterSpace H Δ lam) = Module.finrank K E := by
  let e : (E ⊗[K] CharacterSpace H Δ lam) ≃ₗ[K] E := TensorProduct.rid K E
  exact e.finrank_eq

end BGG.BorelFlag
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction









