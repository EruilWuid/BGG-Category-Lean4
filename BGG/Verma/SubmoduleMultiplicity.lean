import BGG.Verma.AntidominantMultiplicity

/-! Actual composition bounds and nonzero submodules on a regular antidominant orbit. -/
noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
variable {M N : Type*}
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

/-- An actual module embedding can only increase composition multiplicities. -/
theorem characterMultiplicity_le_of_injective
    (hM : IsInCategoryO K L H (nPos H Δ) M)
    (hN : IsInCategoryO K L H (nPos H Δ) N)
    (f : M →ₗ[UniversalEnvelopingAlgebra K L] N) (hf : Function.Injective f)
    (μ : H →ₗ[K] K) : characterMultiplicity H Δ hM μ ≤ characterMultiplicity H Δ hN μ := by
  have he : characterMultiplicity H Δ hM = characterMultiplicity H Δ (hN.submodule f.range) := by
    unfold characterMultiplicity
    congr 1
    exact Subtype.ext (formalCharacter_eq_of_equiv (H:=H) (LinearEquiv.ofInjective f hf))
  have hs := congrArg (fun c => c μ) (characterMultiplicity_submodule_add_quotient H Δ hN f.range)
  have hn := characterMultiplicity_nonneg H Δ (hN.quotient f.range) μ
  simp only [Finsupp.add_apply] at hs
  rw [he]
  omega

/-- The composition coefficient of a simple label is bounded by the actual weight-space dimension at that label. -/
theorem characterMultiplicity_le_weight_character
    (hM : IsInCategoryO K L H (nPos H Δ) M) (μ : H →ₗ[K] K) :
    characterMultiplicity H Δ hM μ ≤ formalCharacter H M μ := by
  obtain ⟨weights,hw⟩ := hM.exists_simple_character_expansion H Δ
  rw [characterMultiplicity_eq_count H Δ hM weights hw μ, hw]
  clear hw
  induction weights with
  | nil => simp
  | cons ν weights ih =>
    by_cases he : ν = μ
    · subst ν
      simpa only [List.count_cons_self, Nat.cast_add, Nat.cast_one, List.map_cons,
        List.sum_cons, Pi.add_apply, Verma.simpleFormalCharacter, Verma.simple_character_highest,
        Nat.cast_one, add_comm] using add_le_add_left ih 1
    · have hn : 0 ≤ Verma.simpleFormalCharacter H Δ ν μ := Int.natCast_nonneg _
      simp only [List.count_cons_of_ne he, List.map_cons, List.sum_cons, Pi.add_apply]
      exact le_trans ih (le_add_of_nonneg_left hn)

namespace Verma
attribute [local instance] lieRingModule lieModule

/-- The simple head occurs exactly once as an actual Verma composition factor. -/
theorem characterMultiplicity_highest (μ : H →ₗ[K] K) :
    characterMultiplicity H Δ (isInCategoryO H Δ μ) μ = 1 := by
  have hb := characterMultiplicity_le_weight_character H Δ (isInCategoryO H Δ μ) μ
  have hp := characterMultiplicity_pos_of_strongLinkage H Δ (strongLinkage_refl H Δ μ)
  have hc : BGG.formalCharacter H (Space H Δ μ) μ = 1 := by
    change (BGG.weightCharacter (M:=Space H Δ μ) μ : ℤ) = 1
    exact_mod_cast character_highest H Δ μ
  rw [hc] at hb
  omega

/-- Every nonzero actual submodule on a regular antidominant orbit has the antidominant simple exactly once. -/
theorem regularAntidominant_submodule_multiplicity {lam : H →ₗ[K] K}
    (hlam : Weight.RegularAntidominantIntegral H Δ lam) (w : (rootSystem H).weylGroup)
    (S : Submodule (UniversalEnvelopingAlgebra K L) (Space H Δ (Center.dotAction H Δ w.val lam)))
    (hS : S ≠ ⊥) :
    characterMultiplicity H Δ
      ((isInCategoryO H Δ (Center.dotAction H Δ w.val lam)).submodule S) lam = 1 := by
  let η := Center.dotAction H Δ w.val lam
  have hO := isInCategoryO H Δ η
  have hSO := hO.submodule S
  letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
  obtain ⟨ν,v,hv,hhighest⟩ := hSO.exists_highestWeightVector H Δ
  let f := HighestWeightQuotient.lift H (nPos H Δ) ν hhighest
  let g := S.subtype.comp f
  have hggen : g (generator H Δ ν) = (v : Space H Δ η) :=
    congrArg Subtype.val (HighestWeightQuotient.lift_generator H (nPos H Δ) ν hhighest)
  have hg : g ≠ 0 := by
    intro he
    have hz : (v : Space H Δ η) = 0 := by rw [← hggen, he]; rfl
    exact hv (Subtype.ext hz)
  have hgi : Function.Injective g := hom_injective H Δ g hg
  have hfi : Function.Injective f := fun x y he => hgi (congrArg S.subtype he)
  have hp := characterMultiplicity_pos_of_embeds H Δ (show Embeds H Δ ν η from ⟨g,hgi⟩)
  obtain ⟨u,hu⟩ := exists_dotAction_of_characterMultiplicity_pos H Δ η ν hp
  have hν : Center.dotAction H Δ (u*w).val lam = ν := by
    change Center.dotAction H Δ (u.val*w.val) lam = ν
    rw [Center.dotAction_mul]
    exact hu
  have hbottom : characterMultiplicity H Δ (isInCategoryO H Δ ν) lam = 1 := by
    rw [← hν]
    exact regularAntidominant_compositionMultiplicity_eq_one H Δ hlam (u*w)
  have hlo := characterMultiplicity_le_of_injective H Δ (isInCategoryO H Δ ν) hSO f hfi lam
  have hhi := characterMultiplicity_le_of_injective H Δ hSO hO S.subtype Subtype.val_injective lam
  have htop := regularAntidominant_compositionMultiplicity_eq_one H Δ hlam w
  change characterMultiplicity H Δ hO lam = 1 at htop
  rw [hbottom] at hlo
  rw [htop] at hhi
  exact le_antisymm hhi hlo

end Verma
end BGG
