import BGG.Verma.DirectTensorFlag
import BGG.Weight.ExtremalWeightBasis
import BGG.Enveloping.TensorCommutor

/-! Realizing any maximal or minimal weight at an end of the tensor flag (§3.6). -/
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

local notation "LeWt" => WeightLE (k := K) (fun j : Δ.support => RootPairing.root (rootSystem H) j)
variable [Module.Finite K E]

theorem first_inclusion (i : Idx) (hi : i.val = 0) :
    ∃ f : Verma.Space H Δ (lam + b.wt i) →ₗ[U] T, Function.Injective f := by
  let A := step H Δ lam b (i.val + 1)
  let J := predecessor H Δ lam b i
  have hz : step H Δ lam b i.val = ⊥ := hi ▸ step_zero H Δ lam b
  have hJ : J = ⊥ := by
    unfold J predecessor
    rw [hz,Submodule.comap_bot,Submodule.ker_subtype]
  let e := (LinearEquiv.ofBijective (layerMap H Δ lam b i) (layerMap_bijective H Δ lam b i)).trans
    (Submodule.quotEquivOfEqBot J hJ)
  exact ⟨A.subtype.comp e.toLinearMap,A.subtype_injective.comp e.injective⟩

theorem last_projection (i : Idx) (hi : i.val + 1 = finrank K E) :
    ∃ f : (T) →ₗ[U] Verma.Space H Δ (lam + b.wt i), Function.Surjective f := by
  let A := step H Δ lam b (i.val + 1)
  let J := predecessor H Δ lam b i
  have ht : A = ⊤ := by unfold A; rw [hi,step_top]
  let e := (LinearEquiv.ofTop A ht).symm
  let g := (LinearEquiv.ofBijective (layerMap H Δ lam b i) (layerMap_bijective H Δ lam b i)).symm
  exact ⟨g.toLinearMap.comp (J.mkQ.comp e.toLinearMap),
    g.surjective.comp (J.mkQ_surjective.comp e.surjective)⟩

variable [IsAlgClosed K]

theorem contains_maximal (μ : Wt) (hm : formalCharacter H E μ ≠ 0)
    (hmax : ∀ η, formalCharacter H E η ≠ 0 → LeWt μ η → μ = η) :
    ∃ f : Verma.Space H Δ (lam + μ) →ₗ[U] T, Function.Injective f := by
  obtain ⟨d,i,hi,hμ⟩ := first_of_maximal H Δ μ hm hmax
  rw [← hμ]
  exact first_inclusion H Δ lam d i hi

theorem surjects_minimal (μ : Wt) (hm : formalCharacter H E μ ≠ 0)
    (hmin : ∀ η, formalCharacter H E η ≠ 0 → LeWt η μ → η = μ) :
    ∃ f : (T) →ₗ[U] Verma.Space H Δ (lam + μ), Function.Surjective f := by
  obtain ⟨d,i,hi,hμ⟩ := last_of_minimal H Δ μ hm hmin
  rw [← hμ]
  exact last_projection H Δ lam d i hi

local instance swappedModule : Module U ((V) ⊗[K] E) :=
  tensorEnvelopingModule (K := K) (L := L) (M := V) (N := E)

theorem right_contains_maximal (μ : Wt) (hm : formalCharacter H E μ ≠ 0)
    (hmax : ∀ η, formalCharacter H E η ≠ 0 → LeWt μ η → μ = η) :
    ∃ f : Verma.Space H Δ (lam + μ) →ₗ[U] ((V) ⊗[K] E), Function.Injective f := by
  obtain ⟨f,hf⟩ := contains_maximal H Δ lam μ hm hmax
  let e := tensorEnvelopingCommutor (K := K) (L := L) (M := E) (N := V)
  exact ⟨e.toLinearMap.comp f,e.injective.comp hf⟩

theorem right_surjects_minimal (μ : Wt) (hm : formalCharacter H E μ ≠ 0)
    (hmin : ∀ η, formalCharacter H E η ≠ 0 → LeWt η μ → η = μ) :
    ∃ f : ((V) ⊗[K] E) →ₗ[U] Verma.Space H Δ (lam + μ), Function.Surjective f := by
  obtain ⟨f,hf⟩ := surjects_minimal H Δ lam μ hm hmin
  let e := tensorEnvelopingCommutor (K := K) (L := L) (M := V) (N := E)
  exact ⟨f.comp e.toLinearMap,hf.comp e.surjective⟩

end BGG.DirectVermaFlag
