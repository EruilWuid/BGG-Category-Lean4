import BGG.Verma.DirectTensorSteps
import BGG.Verma.CharacterIndependence
import BGG.Weight.TensorCharacter

/-! The coefficientwise character computation for the direct proof of §3.6. -/
set_option Elab.async false
noncomputable section
namespace BGG.DirectVermaFlag
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
variable {E : Type*} [AddCommGroup E] [Module K E]
    [Module (UniversalEnvelopingAlgebra K L) E]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
local notation "Idx" => Fin (finrank K E)
local notation "ι" => UniversalEnvelopingAlgebra.ι K
open scoped TensorProduct
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
variable (lam : H →ₗ[K] K)
local notation "V" => Verma.Space H Δ lam
local notation "v₀" => Verma.generator H Δ lam
local notation "T" => E ⊗[K] (V)
attribute [local instance] diagModule diagTower diagComm
variable (b : Ordered H Δ E)

/-- Diagonal tensors of our two homogeneous bases give the genuine
weight multiplicities of the tensor product with the enveloping action. -/
theorem character_tensor (η : Wt) :
    formalCharacter H (T) η = ∑ i, Verma.formalCharacter H Δ lam (η - b.wt i) := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := E)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := E)
  let := Verma.lieRingModule H Δ lam
  let := Verma.lieModule H Δ lam
  let c := Verma.monomialBasis H Δ lam
  let ψ := Verma.monomialWeight H Δ lam
  let t := b.vec.tensorProduct c
  let wt := fun p : Idx × PBW.OrderedWord (finrank K (nNeg H Δ)) => b.wt p.1 + ψ p.2
  have hv : ∀ i h, ⁅h,b.vec i⁆ = b.wt i h • b.vec i := b.eigen
  have hw := Verma.monomialBasis_weight H Δ lam
  have h1 : (weightCharacter (M := T) η : ℤ) =
      ∑ i, Verma.formalCharacter H Δ lam (η - b.wt i) := by
    rw [weightCharacter_tensor_of_weightBases b.vec c b.wt ψ hv hw (Verma.weightSpace_finite H Δ lam)]
    simp only [Nat.cast_sum,Verma.formalCharacter]
  have h2 : ∀ i h, ⁅h,t i⁆ = wt i h • t i := by
    intro i h
    rw [show t i = b.vec i.1 ⊗ₜ[K] c i.2 from Basis.tensorProduct_apply b.vec c i.1 i.2]
    exact (LieModule.mem_weightSpace _ _).mp
      (tmul_mem_weightSpace (b.wt i.1) (ψ i.2)
        ((LieModule.mem_weightSpace _ _).mpr (hv i.1))
        ((LieModule.mem_weightSpace _ _).mpr (hw i.2))) h
  rw [weightCharacter_eq_card_basis t wt h2] at h1
  rw [← h1]
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := T)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := T)
  change (weightCharacter (M := T) η : ℤ) = _
  congr 1
  apply weightCharacter_eq_card_basis
  intro i h
  change ι (h : L) • t i = _
  rw [show t i = b.vec i.1 ⊗ₜ[K] c i.2 from Basis.tensorProduct_apply b.vec c i.1 i.2,
    tensorEnvelopingModule_iota_tmul,b.eigen]
  have hc : ι (h : L) • c i.2 = ψ i.2 h • c i.2 := hw i.2 h
  rw [hc,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,← add_smul]
  rfl

/-- Each translated character is a Verma character at the shifted highest weight. -/
theorem character_sum :
    formalCharacter H (T) = ∑ i, Verma.formalCharacter H Δ (lam + b.wt i) := by
  funext η
  rw [character_tensor H Δ lam b η,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Verma.formalCharacter,Verma.character_formula]
  rw [show η - b.wt i - lam = η - (lam + b.wt i) by abel]

end BGG.DirectVermaFlag
