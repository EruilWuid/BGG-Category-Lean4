import BGG.Weight.RestrictedDualReflexive
import BGG.CategoryO.WeightSubmodule
import Mathlib.RingTheory.FiniteLength

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- The induced enveloping action has precisely the original Lie submodules. -/
def inducedEnvelopingSubmoduleEquiv :
    letI := envelopingModule (LieModule.toEnd K L M)
    Submodule (UniversalEnvelopingAlgebra K L) M ≃o LieSubmodule K L M := by
  letI := envelopingModule (LieModule.toEnd K L M)
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L M)
  refine {
    toFun := fun S => { S.restrictScalars K with lie_mem := ?_ }
    invFun := fun S => { S.toSubmodule.toAddSubmonoid with smul_mem' := ?_ }
    left_inv := ?_
    right_inv := ?_
    map_rel_iff' := Iff.rfl }
  · intro x m hm
    have he := S.smul_mem (UniversalEnvelopingAlgebra.ι K x) hm
    change (envelopingModule _).smul _ _ ∈ S at he
    rw [envelopingModule_ι_smul] at he
    exact he
  · intro a m hm
    apply enveloping_smul_mem S.toSubmodule ?_ a m hm
    intro x v hv
    change (envelopingModule _).smul _ _ ∈ S
    rw [envelopingModule_ι_smul]
    exact S.lie_mem hv
  · intro S; ext m; rfl
  · intro S; ext m; rfl

namespace LieAntiInvolution
variable (τ : LieAntiInvolution K L) (H : LieSubalgebra K L)
  (hL : WeightSemisimple K H L)

/-- The annihilator in the original module of a submodule of the restricted dual. -/
def restrictedAnnihilator :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    LieSubmodule K L (τ.weightDualSubmodule (M := M) H hL) → LieSubmodule K L M := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  intro S
  refine {
    carrier := {m | ∀ φ ∈ S, φ.val m = 0}
    zero_mem' := by intro φ hφ; exact map_zero φ.val
    add_mem' := by
      intro m n hm hn φ hφ
      rw [map_add, hm φ hφ, hn φ hφ, add_zero]
    smul_mem' := by
      intro r m hm φ hφ
      rw [map_smul, hm φ hφ, smul_zero]
    lie_mem := ?_ }
  intro x m hm φ hφ
  have he := hm ⁅τ.toLinearMap x,φ⁆ (S.lie_mem hφ)
  change ⁅τ.toLinearMap x,φ.val⁆ m = 0 at he
  rw [dual_lie_apply, τ.involutive x] at he
  exact he
variable [LieRing.IsNilpotent H]
/-- Restricted annihilation reflects the reversed order, by restricted biduality. -/
theorem restrictedAnnihilator_le_iff (hτ : ∀ h : H, τ.toLinearMap h = h)
    (hM : WeightSemisimple K H M)
    [∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace M χ)] :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    ∀ S T : LieSubmodule K L (τ.weightDualSubmodule (M := M) H hL),
      τ.restrictedAnnihilator H hL S ≤ τ.restrictedAnnihilator H hL T ↔ T ≤ S := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  let W := τ.weightDualSubmodule (M := M) H hL
  intro S T
  constructor
  · intro h ψ hψ
    let Q := W ⧸ S
    let q : W →ₗ⁅K,L⁆ Q := LieSubmodule.Quotient.mk' S
    have hW : WeightSemisimple K H W := τ.weightDual_weightSemisimple H hL
    have hQ : WeightSemisimple K H Q := hW.of_surjective (q.restrictLie H)
      (LieSubmodule.Quotient.surjective_mk' S)
    letI := τ.dualLieRingModule (M := W)
    letI := τ.dualLieModule (M := W)
    have hsurj := τ.weightDualEval_surjective (M := M) H hL hτ hM
    letI := τ.dualLieRingModule (M := Q)
    letI := τ.dualLieModule (M := Q)
    apply (LieSubmodule.Quotient.mk_eq_zero S).mp
    apply τ.weightDualEval_injective H hL hτ hQ
    apply Subtype.ext
    ext φ
    let pull : τ.weightDualSubmodule (M := W) H hL :=
      τ.weightDualMap (M := W) (N := Q) H hL q φ
    change Function.Surjective (τ.weightDualEval (M := M) H hL hM) at hsurj
    obtain ⟨m, hm⟩ := hsurj pull
    have hmem : m ∈ τ.restrictedAnnihilator H hL S := by
      intro θ hθ
      have he := congrArg (fun v => v.val θ) hm
      change θ.val m = φ.val (q θ) at he
      rw [(LieSubmodule.Quotient.mk_eq_zero S).mpr hθ, map_zero] at he
      exact he
    have hz := h hmem ψ hψ
    have he := congrArg (fun v => v.val ψ) hm
    change ψ.val m = φ.val (q ψ) at he
    change φ.val (q ψ) = φ.val 0
    rw [map_zero]
    exact he.symm.trans hz
  · intro h m hm φ hφ
    exact hm φ (h hφ)





/-- Annihilation embeds the opposite submodule lattice into the original one. -/
def restrictedAnnihilatorOrderEmbedding (hτ : ∀ h : H, τ.toLinearMap h = h)
    (hM : WeightSemisimple K H M)
    [∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace M χ)] :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    (LieSubmodule K L (τ.weightDualSubmodule (M := M) H hL))ᵒᵈ ↪o LieSubmodule K L M := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  exact OrderEmbedding.ofMapLEIff (τ.restrictedAnnihilator H hL)
    (τ.restrictedAnnihilator_le_iff H hL hτ hM)

/-- Artinianity of a weight module implies Noetherianity of its actual restricted dual. -/
theorem weightDual_isNoetherian (hτ : ∀ h : H, τ.toLinearMap h = h)
    (hM : WeightSemisimple K H M)
    [∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace M χ)]
    (hArt : letI := envelopingModule (LieModule.toEnd K L M)
      IsArtinian (UniversalEnvelopingAlgebra K L) M) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    letI := τ.weightDualEnvelopingModule (M := M) H hL
    IsNoetherian (UniversalEnvelopingAlgebra K L) (τ.weightDualSubmodule (M := M) H hL) := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  let W := τ.weightDualSubmodule (M := M) H hL
  letI := envelopingModule (LieModule.toEnd K L M)
  letI := τ.weightDualEnvelopingModule (M := M) H hL
  letI : IsArtinian (UniversalEnvelopingAlgebra K L) M := hArt
  let e : (Submodule (UniversalEnvelopingAlgebra K L) W)ᵒᵈ ↪o
      Submodule (UniversalEnvelopingAlgebra K L) M :=
    ((inducedEnvelopingSubmoduleEquiv (K := K) (L := L) (M := W)).toOrderEmbedding.dual.trans
      (τ.restrictedAnnihilatorOrderEmbedding H hL hτ hM)).trans
      (inducedEnvelopingSubmoduleEquiv (K := K) (L := L) (M := M)).symm.toOrderEmbedding
  exact isNoetherian_iff.mpr e.wellFoundedLT








/-- Noetherianity of a weight module implies Artinianity of its actual restricted dual. -/
theorem weightDual_isArtinian (hτ : ∀ h : H, τ.toLinearMap h = h)
    (hM : WeightSemisimple K H M)
    [∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace M χ)]
    (hNoeth : letI := envelopingModule (LieModule.toEnd K L M)
      IsNoetherian (UniversalEnvelopingAlgebra K L) M) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    letI := τ.weightDualEnvelopingModule (M := M) H hL
    IsArtinian (UniversalEnvelopingAlgebra K L) (τ.weightDualSubmodule (M := M) H hL) := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  let W := τ.weightDualSubmodule (M := M) H hL
  letI := envelopingModule (LieModule.toEnd K L M)
  letI := τ.weightDualEnvelopingModule (M := M) H hL
  letI : WellFoundedGT (Submodule (UniversalEnvelopingAlgebra K L) M) :=
    isNoetherian_iff.mp hNoeth
  let e : (Submodule (UniversalEnvelopingAlgebra K L) W)ᵒᵈ ↪o
      Submodule (UniversalEnvelopingAlgebra K L) M :=
    ((inducedEnvelopingSubmoduleEquiv (K := K) (L := L) (M := W)).toOrderEmbedding.dual.trans
      (τ.restrictedAnnihilatorOrderEmbedding H hL hτ hM)).trans
      (inducedEnvelopingSubmoduleEquiv (K := K) (L := L) (M := M)).symm.toOrderEmbedding
  exact e.dual.wellFoundedLT

/-- Finite length passes to the actual restricted transpose dual. -/
theorem weightDual_isFiniteLength (hτ : ∀ h : H, τ.toLinearMap h = h)
    (hM : WeightSemisimple K H M)
    [∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace M χ)]
    (hFL : letI := envelopingModule (LieModule.toEnd K L M)
      IsFiniteLength (UniversalEnvelopingAlgebra K L) M) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    letI := τ.weightDualEnvelopingModule (M := M) H hL
    IsFiniteLength (UniversalEnvelopingAlgebra K L) (τ.weightDualSubmodule (M := M) H hL) := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  letI := envelopingModule (LieModule.toEnd K L M)
  letI := τ.weightDualEnvelopingModule (M := M) H hL
  obtain ⟨hn,ha⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hFL
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨τ.weightDual_isNoetherian H hL hτ hM ha, τ.weightDual_isArtinian H hL hτ hM hn⟩
end LieAntiInvolution
end BGG
