import BGG.CategoryO.RegularProjectiveDimension
import BGG.CategoryO.CentralBlockClosure

noncomputable section
namespace BGG.RegularBlockDimension
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "D" => Weight.weylLength H Δ (RootWords.longest (rootSystem H) Δ)
local instance block_noetherian : IsNoetherianRing U := enveloping_isNoetherianRing

/-- Every actual composition factor inherits the generalized central character. -/
theorem centralCharacter_of_positive_multiplicity {M : Type u} [AddCommGroup M] [Module K M]
    [Module U M] [IsScalarTower K U M] [SMulCommClass U K M]
    (hM : IsInCategoryO K L H (nPos H Δ) M) (χ : Subalgebra.center K U →ₐ[K] K)
    (hc : CategoryO.HasGeneralizedCentralCharacter χ M) (ν : H →ₗ[K] K)
    (hp : 0 < characterMultiplicity H Δ hM ν) : Center.centralCharacter H Δ ν = χ := by
  classical
  have aux : ∀ {Y : Type u} [AddCommGroup Y] [Module U Y], IsFiniteLength U Y →
      ∀ [Module K Y] [IsScalarTower K U Y] [SMulCommClass U K Y],
      ∀ hY : IsInCategoryO K L H (nPos H Δ) Y, CategoryO.HasGeneralizedCentralCharacter χ Y →
      0 < characterMultiplicity H Δ hY ν → Center.centralCharacter H Δ ν = χ := by
    intro Y _ _ hY
    induction hY with
    | of_subsingleton =>
      intro _ _ _ hY _ hpY
      have hz : characterMultiplicity H Δ hY = 0 := by
        apply characterMultiplicity_eq_list_sum H Δ hY []
        exact (hY.formalCharacter_eq_zero_iff H Δ).mpr inferInstance
      rw [hz, Finsupp.zero_apply] at hpY
      omega
    | @of_simple_quotient Y _ _ Q _ hQ ih =>
      intro _ _ _ hY hcY hpY
      by_cases hs : 0 < characterMultiplicity H Δ (hY.submodule Q) ν
      · exact ih (hY.submodule Q) (CategoryO.HasGeneralizedCentralCharacter.submodule χ hcY Q) hs
      obtain ⟨η, ⟨e⟩⟩ := (hY.quotient Q).exists_simpleQuotient_equiv H Δ
      have hmult := (ProjectiveMultiplicity.characterMultiplicity_equiv H Δ (hY.quotient Q)
        (Verma.simpleQuotient_isInCategoryO H Δ η) e).trans (characterMultiplicity_simple H Δ η)
      have he : η = ν := by
        by_contra hne
        have ha := congrArg (fun c => c ν) (characterMultiplicity_submodule_add_quotient H Δ hY Q)
        simp only [Finsupp.add_apply, hmult, Finsupp.single_eq_of_ne (Ne.symm hne), add_zero] at ha
        omega
      subst η
      letI : Nontrivial (Y ⧸ Q) := IsSimpleModule.nontrivial U _
      exact CategoryO.scalar_character_eq_of_generalized χ _
        (CategoryO.HasGeneralizedCentralCharacter.quotient χ hcY Q)
        (Center.central_smul_of_simpleQuotient_equiv H Δ ν e)
  exact aux (hM.isFiniteLength H Δ) hM hc hp

/-- The ambient projective dimension of each object of a regular integral central block. -/
theorem central_block_projectiveDimension_le (lam : H →ₗ[K] K) (hl : DominantIntegral H Δ lam)
    (X : CategoryO.{u,u,u} K L H (nPos H Δ))
    (hc : CategoryO.HasGeneralizedCentralCharacter (Center.centralCharacter H Δ lam) X.obj) :
    projectiveDimension X ≤ (2 * D : ℕ) := by
  apply (projectiveDimension_le_iff _ _).2
  apply RegularProjectiveDimension.dimensionLT_of_composition_support H Δ X.property
  intro ν hp
  have he := centralCharacter_of_positive_multiplicity H Δ X.property _ hc ν hp
  obtain ⟨v, hv⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ ν lam).mp he
  rw [← hv]
  letI := (projectiveDimension_le_iff _ _).1
    (RegularProjectiveDimension.simple_projectiveDimension_le H Δ lam hl v)
  exact hasProjectiveDimensionLT_of_ge _ (2 * D - Weight.weylLength H Δ v + 1) _ (by omega)
end BGG.RegularBlockDimension
