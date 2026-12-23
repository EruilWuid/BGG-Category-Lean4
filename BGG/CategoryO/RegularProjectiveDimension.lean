import BGG.CategoryO.VermaHigherExtBounds
import BGG.CategoryO.StandardFiltrationCriterionExt
import BGG.CategoryO.SimpleSelfExt
import BGG.Verma.SubmoduleMultiplicity
import BGG.Weight.LongestWeylRho
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

noncomputable section
namespace BGG.RegularProjectiveDimension
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local instance linkage_noetherian :
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
local instance linkage_enoughProjectives :
    EnoughProjectives (CategoryO.{u,u,u} K L H (nPos H Δ)) := CategoryO.enoughProjectives H Δ
local instance linkage_hasExt : HasExt.{u} (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  hasExt_of_enoughProjectives.{u} (CategoryO.{u,u,u} K L H (nPos H Δ))

open StandardFiltrationCriterion
-- Weyl group indices refer to the given Cartan root system.
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "len" => Weight.weylLength H Δ
local notation "D" => Weight.weylLength H Δ (RootWords.longest (rootSystem H) Δ)

/-- The projective dimension of a Verma module is bounded by actual Weyl length. -/
theorem verma_projectiveDimension_le (lam : H →ₗ[K] K) (hl : DominantIntegral H Δ lam) (w : (rootSystem H).weylGroup) :
    projectiveDimension (NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ w.val lam))
      ≤ (len w : ℕ) := by
  apply (projectiveDimension_le_iff _ _).2
  apply HasProjectiveDimensionLT.mk
  intro i hi Y e
  exact (VermaHigherExtBounds.ext_subsingleton_above_length H Δ lam hl w Y i hi).elim _ _

/-- The longest element bounds the Lie-theoretic Weyl length. -/
theorem length_le_longest (w : (rootSystem H).weylGroup) : len w ≤ D := by
  rw [Weight.weylLength_eq_card_inversions, Weight.weylLength_eq_card_inversions]
  change (RootWords.inversions (rootSystem H) Δ w).card ≤
    (RootWords.inversions (rootSystem H) Δ (RootWords.longest (rootSystem H) Δ)).card
  rw [← RootWords.length_eq_card_inversions, ← RootWords.length_eq_card_inversions]
  exact RootWords.length_longest (rootSystem H) Δ w

/-- A common strict projective-dimension bound on the actual simple factors extends to the object. -/
theorem dimensionLT_of_composition_support {M : Type u} [AddCommGroup M] [Module K M]
    [Module U M] [IsScalarTower K U M] [SMulCommClass U K M]
    (hM : IsInCategoryO K L H (nPos H Δ) M) (n : ℕ)
    (hs : ∀ ν, 0 < characterMultiplicity H Δ hM ν →
      HasProjectiveDimensionLT (NativeVermaExtensions.simpleObj H Δ ν) n) :
    HasProjectiveDimensionLT (criterionObj H Δ hM) n := by
  classical
  have aux : ∀ {Y : Type u} [AddCommGroup Y] [Module U Y], IsFiniteLength U Y →
      ∀ [Module K Y] [IsScalarTower K U Y] [SMulCommClass U K Y],
      ∀ hY : IsInCategoryO K L H (nPos H Δ) Y,
      (∀ ν, 0 < characterMultiplicity H Δ hY ν →
        HasProjectiveDimensionLT (NativeVermaExtensions.simpleObj H Δ ν) n) →
      HasProjectiveDimensionLT (criterionObj H Δ hY) n := by
    intro Y _ _ hY
    induction hY with
    | of_subsingleton =>
      intro _ _ _ hY _
      have hz : Limits.IsZero (criterionObj H Δ hY) := by
        rw [Limits.IsZero.iff_id_eq_zero]
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        ext x
        exact Subsingleton.elim _ _
      letI := hz.hasProjectiveDimensionLT_zero
      exact hasProjectiveDimensionLT_of_ge _ 0 n (Nat.zero_le _)
    | @of_simple_quotient Y _ _ Q _ hQ ih =>
      intro _ _ _ hY hsY
      have hadd (ν : H →ₗ[K] K) := congrArg (fun c => c ν)
        (characterMultiplicity_submodule_add_quotient H Δ hY Q)
      simp only [Finsupp.add_apply] at hadd
      have hsub := ih (hY.submodule Q) (fun ν hp => hsY ν (by
        have := characterMultiplicity_nonneg H Δ (hY.quotient Q) ν
        have := hadd ν
        omega))
      obtain ⟨ν, ⟨e⟩⟩ := (hY.quotient Q).exists_simpleQuotient_equiv H Δ
      have hmult := (ProjectiveMultiplicity.characterMultiplicity_equiv H Δ (hY.quotient Q)
        (Verma.simpleQuotient_isInCategoryO H Δ ν) e).trans (characterMultiplicity_simple H Δ ν)
      have hp : 0 < characterMultiplicity H Δ hY ν := by
        have ha := hadd ν
        rw [hmult, Finsupp.single_eq_same] at ha
        have := characterMultiplicity_nonneg H Δ (hY.submodule Q) ν
        omega
      letI := hsY ν hp
      let iso : criterionObj H Δ (hY.quotient Q) ≅ NativeVermaExtensions.simpleObj H Δ ν :=
        ObjectProperty.isoMk _ e.toModuleIso
      exact (submoduleSequence_shortExact H Δ hY Q).hasProjectiveDimensionLT_X₂ n hsub
        (hasProjectiveDimensionLT_of_iso iso.symm n)
  exact aux (hM.isFiniteLength H Δ) hM hs

/-- Every simple in the maximal submodule has a strictly longer orbit index. -/
theorem maximal_factor_longer (lam : H →ₗ[K] K) (hl : DominantIntegral H Δ lam) (w : (rootSystem H).weylGroup)
    (ν : H →ₗ[K] K) (hp : 0 < characterMultiplicity H Δ
      ((Verma.isInCategoryO H Δ (Center.dotAction H Δ w.val lam)).submodule
        (Verma.maximalSubmodule H Δ (Center.dotAction H Δ w.val lam))) ν) :
    ∃ v : (rootSystem H).weylGroup, Center.dotAction H Δ v.val lam = ν ∧ len w < len v := by
  classical
  let μ := Center.dotAction H Δ w.val lam
  have hne : μ ≠ ν := by
    intro he
    subst ν
    have ha := congrArg (fun c => c μ) (characterMultiplicity_submodule_add_quotient H Δ
      (Verma.isInCategoryO H Δ μ) (Verma.maximalSubmodule H Δ μ))
    have hq : characterMultiplicity H Δ ((Verma.isInCategoryO H Δ μ).quotient
        (Verma.maximalSubmodule H Δ μ)) μ = 1 := by
      change characterMultiplicity H Δ (Verma.simpleQuotient_isInCategoryO H Δ μ) μ = 1
      rw [characterMultiplicity_simple, Finsupp.single_eq_same]
    simp only [Finsupp.add_apply, Verma.characterMultiplicity_highest, hq] at ha
    omega
  have hpos : 0 < characterMultiplicity H Δ (Verma.isInCategoryO H Δ μ) ν := by rwa [Verma.characterMultiplicity_maximal_of_ne H Δ μ ν hne]
  obtain ⟨r, hr⟩ := Verma.exists_dotAction_of_characterMultiplicity_pos H Δ μ ν hpos
  let v := r * w
  have he : Center.dotAction H Δ v.val lam = ν := by
    change Center.dotAction H Δ (r.val * w.val) lam = ν
    rw [Center.dotAction_mul]
    exact hr
  have hlink := Verma.strongLinkage_of_characterMultiplicity_pos H Δ μ ν hpos
  rw [← he] at hlink
  have hbr := (Weight.dominant_strongLinkage_iff_weylBruhatLE H Δ hl v w).mp hlink
  exact ⟨v, he, (Weight.weylBruhatLE_eq_or_length_lt H Δ hbr).resolve_left
    (fun h => hne (by change Center.dotAction H Δ w.val lam = ν; rw [h]; exact he))⟩

/-- The simple upper bound of Humphreys 6.9 on every dominant integral dot orbit. -/
theorem simple_projectiveDimension_le (lam : H →ₗ[K] K) (hl : DominantIntegral H Δ lam) (w : (rootSystem H).weylGroup) :
    projectiveDimension (NativeVermaExtensions.simpleObj H Δ (Center.dotAction H Δ w.val lam))
      ≤ (2 * D - len w : ℕ) := by
  suffices h : ∀ k : ℕ, ∀ w : (rootSystem H).weylGroup, D - len w = k →
      HasProjectiveDimensionLE (NativeVermaExtensions.simpleObj H Δ
        (Center.dotAction H Δ w.val lam)) (2 * D - len w) by
    exact (projectiveDimension_le_iff _ _).2 (h _ w rfl)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w hw
    let μ := Center.dotAction H Δ w.val lam
    have hle := length_le_longest H Δ w
    apply (SimpleSelfExt.simpleQuotientSequence_shortExact H Δ μ).hasProjectiveDimensionLT_X₃
      (2 * D - len w)
    · apply dimensionLT_of_composition_support H Δ
        ((Verma.isInCategoryO H Δ μ).submodule (Verma.maximalSubmodule H Δ μ))
      intro ν hp
      obtain ⟨v, he, hlt⟩ := maximal_factor_longer H Δ lam hl w ν hp
      have hle' := length_le_longest H Δ v
      letI := ih (D - len v) (by omega) v rfl
      rw [← he]
      exact hasProjectiveDimensionLT_of_ge _ (2 * D - len v + 1) _ (by omega)
    · letI := (projectiveDimension_le_iff _ _).1 (verma_projectiveDimension_le H Δ lam hl w)
      exact hasProjectiveDimensionLT_of_ge _ (len w + 1) _ (by omega)
end BGG.RegularProjectiveDimension
