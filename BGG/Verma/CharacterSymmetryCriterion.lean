import BGG.Verma.IntegrableWeights
import BGG.Verma.SimpleCharacter
import BGG.Weight.FiniteReflection
import BGG.Center.DominantOrbit

/-! Weyl invariance detects finite-dimensional simple modules, and an
extremal weight is not the midpoint of two distinct weights. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma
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

open LieModule
attribute [local instance] simpleLieRingModule simpleLieModule
variable (lam : H →ₗ[K] K)
local notation "S" => SimpleQuotient H Δ lam
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "roots" => fun i : Δ.support => RootPairing.root (rootSystem H) i
local notation "leW" => WeightLE (k:=K) (roots)

theorem finite_of_support_weyl
    (hs : ∀ (g : W) (μ : Wt), weightCharacter (M:=S) μ ≠ 0 →
      weightCharacter (M:=S) (g • μ) ≠ 0) :
    Module.Finite K (S) := by
  have hO := simpleQuotient_isInCategoryO H Δ lam
  apply hO.2.1.finite_of_finite_support _ (hO.weightSpace_finite H Δ)
  apply (Center.finite_weyl_bounded_weights H Δ lam).subset
  intro μ hμ g
  let w : W := ⟨g.val,Center.simpleReflectionGroup_le_weylGroup H Δ g.property⟩
  have hne : weightCharacter (M:=S) μ ≠ 0 := by
    let := hO.weightSpace_finite H Δ μ
    have hm : (weightSpace (S) μ).toSubmodule ≠ ⊥ :=
      fun he => hμ (LieSubmodule.toSubmodule_injective he)
    obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
    exact Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨x,hx⟩,fun h => hx' (congrArg Subtype.val h)⟩)
  exact not_not.mp fun h => hs w μ hne (simple_character_eq_zero_of_not_le H Δ lam _ h)

theorem simple_finite_iff_weyl [IsAlgClosed K] :
    Module.Finite K (S) ↔ ∀ (g : W) (μ : Wt),
      weightCharacter (M:=S) (g • μ) = weightCharacter (M:=S) μ := by
  constructor
  · intro h
    let := h
    exact WeightReflection.weightCharacter_weyl H
  · intro h
    exact finite_of_support_weyl H Δ lam fun g μ hμ => by rw [h];exact hμ

theorem extremal_midpoint [IsAlgClosed K] (hl : DominantIntegral H Δ lam) (g : W) (δ : Wt)
    (hp : weightCharacter (M:=S) (g • lam + δ) ≠ 0)
    (hm : weightCharacter (M:=S) (g • lam - δ) ≠ 0) : δ = 0 := by
  let := simpleQuotient_finite_of_dominantIntegral H Δ lam hl
  have hp' : leW (lam + g⁻¹ • δ) lam := by
    by_contra hn
    apply hp
    rw [← WeightReflection.weightCharacter_weyl H g⁻¹,smul_add,inv_smul_smul]
    exact simple_character_eq_zero_of_not_le H Δ lam _ hn
  have hm' : leW (lam - g⁻¹ • δ) lam := by
    by_contra hn
    apply hm
    rw [← WeightReflection.weightCharacter_weyl H g⁻¹,smul_sub,inv_smul_smul]
    exact simple_character_eq_zero_of_not_le H Δ lam _ hn
  have hrev : leW lam (lam + g⁻¹ • δ) := by
    obtain ⟨c,hc⟩ := hm'
    refine ⟨c,?_⟩
    rw [← hc]
    abel
  have he := add_eq_left.mp (weightLE_antisymm Δ.linearIndepOn_root hp' hrev)
  exact (smul_eq_zero_iff_eq _).mp he

theorem extremal_root_alternative [IsAlgClosed K] (hl : DominantIntegral H Δ lam)
    (g : W) (a : H.root) :
    weightCharacter (M:=S) (g • lam + (rootSystem H).root a) = 0 ∨
      weightCharacter (M:=S) (g • lam - (rootSystem H).root a) = 0 := by
  by_contra! h
  exact (rootSystem H).ne_zero a (extremal_midpoint H Δ lam hl g _ h.1 h.2)

end BGG.Verma
