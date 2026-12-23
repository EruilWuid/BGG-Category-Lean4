import BGG.Verma.DirectTensorLayers
import BGG.Verma.DirectTensorCharacter

/-! The direct proof of §3.6: explicit generators, highest-weight quotients
and a coefficientwise comparison of characters. -/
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

variable [Module.Finite K E]

include b in
theorem tensor_in_O : IsInCategoryO K L H (nPos H Δ) (T) := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := E)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := E)
  exact IsInCategoryO.tensor_finite_weight H (nPos H Δ)
    (weightSemisimple_of_basis b.vec b.wt b.eigen) (Verma.isInCategoryO H Δ lam)

/-- Every explicitly defined layer map is bijective. -/
theorem layerMap_bijective (i : Idx) : Function.Bijective (layerMap H Δ lam b i) :=
  bijective_of_character H Δ (tensor_in_O H Δ lam b)
    (step H Δ lam b) (step_mono H Δ lam b) (step_zero H Δ lam b) (step_top H Δ lam b)
    (fun j => lam + b.wt j) (layerMap H Δ lam b) (layerMap_surjective H Δ lam b)
    (character_sum H Δ lam b) i

/-- The flag has exactly the prefix spans as its submodules. -/
def flag : VermaFiltration (M := T) H Δ where
  length := finrank K E
  step := step H Δ lam b
  monotone := step_mono H Δ lam b
  zero := step_zero H Δ lam b
  exhaustive := step_top H Δ lam b
  label i := lam + b.wt i
  factor i := (LinearEquiv.ofBijective (layerMap H Δ lam b i)
    (layerMap_bijective H Δ lam b i)).symm

theorem flag_multiplicity (η : Wt) :
    ((flag H Δ lam b).multiplicity η : ℤ) = formalCharacter H E (η - lam) := by
  rw [← b.count H Δ]
  change (Nat.card {i : Idx // lam + b.wt i = η} : ℤ) = _
  have he : {i : Idx | lam + b.wt i = η} = {i : Idx | b.wt i = η - lam} := by
    ext i
    simp only [Set.mem_ofPred_eq,eq_sub_iff_add_eq,add_comm]
  exact congrArg (fun s : Set (Idx) => (Nat.card s : ℤ)) he

/-- No chosen basis or semisimplicity premise remains for finite-dimensional E. -/
theorem tensor_verma_flag [IsAlgClosed K] :
    ∃ F : VermaFiltration (M := T) H Δ, F.length = finrank K E ∧
      ∀ η, (F.multiplicity η : ℤ) = formalCharacter H E (η - lam) := by
  obtain ⟨d⟩ := exists_ordered (E := E) H Δ
  exact ⟨flag H Δ lam d,rfl,flag_multiplicity H Δ lam d⟩

end BGG.DirectVermaFlag
