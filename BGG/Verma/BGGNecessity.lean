import BGG.Verma.CompositionSupport
import BGG.Verma.GeneralStrongLinkage
import BGG.CategoryO.MultiplicitySums
import BGG.Jantzen.ActualCharacterSum

/-! Actual Jantzen character sums imply the necessary BGG linkage and the complete Bruhat criterion. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open Jantzen.Deformation
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] lieRingModule lieModule
local instance bggNecessity_noetherian : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing

/-- Every wall in the actual Jantzen sum is one directed strong-linkage step. -/
theorem wallReflectedWeight_strongLinkageStep (lam : H →ₗ[K] K) (a : PositiveWall H Δ lam) :
    StrongLinkageStep H Δ (wallReflectedWeight H Δ lam a) lam := by
  exact ⟨wallRoot H Δ lam a, a.val.property, wallMultiplicity H Δ lam a,
    wallMultiplicity_pos H Δ lam a, wallMultiplicity_value H Δ lam a,
    wallReflectedWeight_eq H Δ lam a⟩

/-- A positive Jantzen wall changes the highest weight strictly. -/
theorem wallReflectedWeight_ne (lam : H →ₗ[K] K) (a : PositiveWall H Δ lam) :
    wallReflectedWeight H Δ lam a ≠ lam := by
  rw [wallReflectedWeight_eq]
  intro he
  have hz := sub_eq_self.mp he
  exact (smul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (wallMultiplicity_pos H Δ lam a)))
    ((rootSystem H).ne_zero (wallRoot H Δ lam a))) hz

/-- The actual finite Jantzen character sum gives the same finite sum of composition multiplicities. -/
theorem exists_jantzen_multiplicity_sum (lam μ : H →ₗ[K] K) :
    ∃ N : ℕ, 0 < N ∧
      (∑ i : Fin N, characterMultiplicity H Δ
        ((isInCategoryO H Δ lam).submodule (reducedFiltration H Δ lam (i.val+1))) μ) =
      ∑ a : PositiveWall H Δ lam,
        characterMultiplicity H Δ (isInCategoryO H Δ (wallReflectedWeight H Δ lam a)) μ := by
  obtain ⟨N,hN,_,he⟩ := actual_character_sum H Δ lam
  have he' : (∑ i : Fin N, BGG.formalCharacter H (reducedFiltration H Δ lam (i.val+1))) =
      ∑ a : PositiveWall H Δ lam, BGG.formalCharacter H (Space H Δ (wallReflectedWeight H Δ lam a)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => BGG.formalCharacter H (reducedFiltration H Δ lam (i+1)))]
    exact he
  have hm := characterMultiplicity_sum_eq_of_character_sum_eq H Δ
    (fun i : Fin N => ↥(reducedFiltration H Δ lam (i.val+1)))
    (fun a : PositiveWall H Δ lam => Space H Δ (wallReflectedWeight H Δ lam a))
    (fun i => (isInCategoryO H Δ lam).submodule (reducedFiltration H Δ lam (i.val+1)))
    (fun a => isInCategoryO H Δ (wallReflectedWeight H Δ lam a)) he'
  refine ⟨N,hN,?_⟩
  simpa only [Finsupp.finsetSum_apply] using congrArg (fun c => c μ) hm

/-- A non-highest composition label already occurs in one strictly lower wall-reflected Verma module. -/
theorem exists_wall_of_characterMultiplicity_pos (lam μ : H →ₗ[K] K)
    (hne : lam ≠ μ) (hp : 0 < characterMultiplicity H Δ (isInCategoryO H Δ lam) μ) :
    ∃ a : PositiveWall H Δ lam,
      0 < characterMultiplicity H Δ (isInCategoryO H Δ (wallReflectedWeight H Δ lam a)) μ := by
  obtain ⟨N,hN,hs⟩ := exists_jantzen_multiplicity_sum H Δ lam μ
  have hfirst : 0 < characterMultiplicity H Δ
      ((isInCategoryO H Δ lam).submodule (reducedFiltration H Δ lam 1)) μ := by
    rw [reducedFiltration_one]
    rwa [← characterMultiplicity_maximal_of_ne H Δ lam μ hne]
  have hle := Finset.single_le_sum
    (s:=Finset.univ) (f:=fun i : Fin N => characterMultiplicity H Δ
      ((isInCategoryO H Δ lam).submodule (reducedFiltration H Δ lam (i.val+1))) μ)
    (fun i _ => characterMultiplicity_nonneg H Δ _ μ) (Finset.mem_univ (⟨0,hN⟩ : Fin N))
  have hsum : 0 < ∑ a : PositiveWall H Δ lam,
      characterMultiplicity H Δ (isInCategoryO H Δ (wallReflectedWeight H Δ lam a)) μ := by
    rw [← hs]
    exact lt_of_lt_of_le hfirst hle
  by_contra! hn
  have hnonpos : (∑ a : PositiveWall H Δ lam,
      characterMultiplicity H Δ (isInCategoryO H Δ (wallReflectedWeight H Δ lam a)) μ) ≤ 0 :=
    Finset.sum_nonpos (fun a _ => hn a)
  exact (not_le_of_gt hsum) hnonpos

/-- Humphreys 5.1: positive actual composition multiplicity forces a directed root-reflection chain. -/
theorem strongLinkage_of_characterMultiplicity_pos (lam μ : H →ₗ[K] K)
    (hp : 0 < characterMultiplicity H Δ (isInCategoryO H Δ lam) μ) :
    StrongLinkage H Δ μ lam := by
  let := rootWeightOrder Δ
  let S : Set (H →ₗ[K] K) := Set.range (fun w : Center.simpleReflectionGroup H Δ =>
    Center.dotAction H Δ w lam)
  have hw : S.WellFoundedOn (fun ν η => ν < η) := (Center.dotOrbit_finite H Δ lam).wellFoundedOn
  have hall : ∀ ν ∈ S, ∀ μ : H →ₗ[K] K,
      0 < characterMultiplicity H Δ (isInCategoryO H Δ ν) μ → StrongLinkage H Δ μ ν := by
    intro ν hν
    apply hw.induction hν
    intro ν hν ih μ hp
    by_cases he : ν = μ
    · subst μ
      exact strongLinkage_refl H Δ ν
    obtain ⟨a,ha⟩ := exists_wall_of_characterMultiplicity_pos H Δ ν μ he hp
    let ν' := wallReflectedWeight H Δ ν a
    have hstep : StrongLinkageStep H Δ ν' ν := wallReflectedWeight_strongLinkageStep H Δ ν a
    have hlt : ν' < ν := lt_of_le_of_ne (strongLinkageStep_weightLE H Δ hstep)
      (wallReflectedWeight_ne H Δ ν a)
    have hν' : ν' ∈ S := by
      obtain ⟨w,hw⟩ := hν
      change Center.dotAction H Δ w.val lam = ν at hw
      refine ⟨rootReflectionGroup H Δ (wallRoot H Δ ν a) * w, ?_⟩
      change Center.dotAction H Δ
        (RootPairing.Equiv.reflection (rootSystem H) (wallRoot H Δ ν a) * w.val) lam = ν'
      rw [Center.dotAction_mul,hw]
      rfl
    exact (ih ν' hν' hlt μ ha).tail hstep
  exact hall lam ⟨1,Center.dotAction_one H Δ lam⟩ μ hp

/-- The full actual BGG composition criterion at arbitrary highest weights. -/
theorem characterMultiplicity_pos_iff_strongLinkage (lam μ : H →ₗ[K] K) :
    0 < characterMultiplicity H Δ (isInCategoryO H Δ lam) μ ↔ StrongLinkage H Δ μ lam :=
  ⟨strongLinkage_of_characterMultiplicity_pos H Δ lam μ,
    characterMultiplicity_pos_of_strongLinkage H Δ⟩

/-- The full actual BGG equivalence between a Verma embedding and directed strong linkage. -/
theorem embeds_iff_strongLinkage (lam μ : H →ₗ[K] K) :
    Embeds H Δ μ lam ↔ StrongLinkage H Δ μ lam :=
  ⟨fun h => strongLinkage_of_characterMultiplicity_pos H Δ lam μ
    (characterMultiplicity_pos_of_embeds H Δ h), strongLinkage_embeds H Δ⟩

/-- Humphreys 5.2: actual composition factors on a regular antidominant integral orbit are exactly Bruhat comparisons. -/
theorem characterMultiplicity_pos_iff_weylBruhatLE {lam : H →ₗ[K] K}
    (hlam : Weight.RegularAntidominantIntegral H Δ lam)
    (u v : (rootSystem H).weylGroup) :
    0 < characterMultiplicity H Δ (isInCategoryO H Δ (Center.dotAction H Δ v.val lam))
      (Center.dotAction H Δ u.val lam) ↔ Weight.WeylBruhatLE H Δ u v := by
  rw [characterMultiplicity_pos_iff_strongLinkage]
  exact (Weight.weylBruhatLE_iff_strongLinkage H Δ hlam u v).symm

/-- The corresponding actual Verma embedding criterion on that orbit. -/
theorem embeds_iff_weylBruhatLE {lam : H →ₗ[K] K}
    (hlam : Weight.RegularAntidominantIntegral H Δ lam)
    (u v : (rootSystem H).weylGroup) :
    Embeds H Δ (Center.dotAction H Δ u.val lam) (Center.dotAction H Δ v.val lam) ↔
      Weight.WeylBruhatLE H Δ u v := by
  rw [embeds_iff_strongLinkage]
  exact (Weight.weylBruhatLE_iff_strongLinkage H Δ hlam u v).symm

end BGG.Verma


