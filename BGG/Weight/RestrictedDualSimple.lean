import BGG.Weight.RestrictedDualAnnihilator
import Mathlib.RingTheory.SimpleModule.Basic

noncomputable section
namespace BGG.LieAntiInvolution
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  (τ : LieAntiInvolution K L) (H : LieSubalgebra K L)
  (hL : WeightSemisimple K H L)

@[simp] theorem restrictedAnnihilator_bot :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    τ.restrictedAnnihilator (M := M) H hL ⊥ = ⊤ := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  ext m
  simp [restrictedAnnihilator]

variable [LieRing.IsNilpotent H]
@[simp] theorem restrictedAnnihilator_top (hτ : ∀ h : H, τ.toLinearMap h = h)
    (hM : WeightSemisimple K H M) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    τ.restrictedAnnihilator (M := M) H hL ⊤ = ⊥ := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  apply le_antisymm _ bot_le
  intro m hm
  change m = 0
  apply τ.weightDualEval_injective H hL hτ hM
  apply Subtype.ext
  ext φ
  exact (hm φ (by trivial)).trans (map_zero φ.val).symm

/-- Simplicity passes to the actual restricted contragredient module. -/
theorem weightDual_isSimpleModule (hτ : ∀ h : H, τ.toLinearMap h = h)
    (hM : WeightSemisimple K H M)
    [∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace M χ)]
    (hS : letI := envelopingModule (LieModule.toEnd K L M)
      IsSimpleModule (UniversalEnvelopingAlgebra K L) M) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    letI := τ.weightDualEnvelopingModule (M := M) H hL
    IsSimpleModule (UniversalEnvelopingAlgebra K L) (τ.weightDualSubmodule (M := M) H hL) := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  let W := τ.weightDualSubmodule (M := M) H hL
  letI := envelopingModule (LieModule.toEnd K L M)
  letI := τ.weightDualEnvelopingModule (M := M) H hL
  letI : IsSimpleModule (UniversalEnvelopingAlgebra K L) M := hS
  letI : IsSimpleOrder (LieSubmodule K L M) :=
    (inducedEnvelopingSubmoduleEquiv (K := K) (L := L) (M := M)).symm.isSimpleOrder
  have hi := (τ.restrictedAnnihilatorOrderEmbedding H hL hτ hM).injective
  have hbt : (⊥ : LieSubmodule K L W) ≠ ⊤ := by
    intro he
    have ha := congrArg (τ.restrictedAnnihilator H hL) he
    rw [τ.restrictedAnnihilator_bot, τ.restrictedAnnihilator_top H hL hτ hM] at ha
    exact top_ne_bot ha
  letI : Nontrivial (LieSubmodule K L W) := ⟨⟨⊥, ⊤, hbt⟩⟩
  letI : IsSimpleOrder (LieSubmodule K L W) := {
    eq_bot_or_eq_top := fun S => by
      rcases eq_bot_or_eq_top (τ.restrictedAnnihilator H hL S) with hs | hs
      · right
        apply hi
        change τ.restrictedAnnihilator H hL S = τ.restrictedAnnihilator H hL ⊤
        simpa only [τ.restrictedAnnihilator_top H hL hτ hM] using hs
      · left
        apply hi
        change τ.restrictedAnnihilator H hL S = τ.restrictedAnnihilator H hL ⊥
        simpa only [τ.restrictedAnnihilator_bot] using hs }
  exact (isSimpleModule_iff _ _).mpr
    (inducedEnvelopingSubmoduleEquiv (K := K) (L := L) (M := W)).isSimpleOrder


variable {N : Type*} [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]
/-- The actual restricted transpose of a surjection is injective. -/
theorem weightDualMap_injective (f : M →ₗ⁅K,L⁆ N) (hf : Function.Surjective f) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    letI := τ.dualLieRingModule (M := N)
    letI := τ.dualLieModule (M := N)
    Function.Injective (τ.weightDualMap H hL f) := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  letI := τ.dualLieRingModule (M := N)
  letI := τ.dualLieModule (M := N)
  intro φ ψ he
  apply Subtype.ext
  ext n
  obtain ⟨m,rfl⟩ := hf n
  exact congrArg (fun v => v.val m) he

/-- The annihilator of a restricted transpose image is the original kernel. -/
theorem restrictedAnnihilator_range (hτ : ∀ h : H, τ.toLinearMap h = h)
    (hN : WeightSemisimple K H N) (f : M →ₗ⁅K,L⁆ N) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    letI := τ.dualLieRingModule (M := N)
    letI := τ.dualLieModule (M := N)
    τ.restrictedAnnihilator H hL (τ.weightDualMap H hL f).range = f.ker := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  letI := τ.dualLieRingModule (M := N)
  letI := τ.dualLieModule (M := N)
  ext m
  constructor
  · intro hm
    change f m = 0
    apply τ.weightDualEval_injective H hL hτ hN
    apply Subtype.ext
    ext φ
    exact (hm _ ⟨φ,rfl⟩).trans (map_zero φ.val).symm
  · intro hm φ hφ
    obtain ⟨ψ,rfl⟩ := hφ
    change ψ.val (f m) = 0
    change f m = 0 at hm
    rw [hm, map_zero]
end BGG.LieAntiInvolution
