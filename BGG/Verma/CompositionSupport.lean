import BGG.Verma.StrongLinkage
import BGG.CategoryO.CharacterCentralExpansion
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Actual composition support needed for finite-orbit induction in BGG necessity. -/
noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- The actual multiplicity equals the number of occurrences in any simple-character expansion. -/
theorem characterMultiplicity_eq_count (hM : IsInCategoryO K L H (nPos H Δ) M)
    (weights : List (H →ₗ[K] K))
    (hw : formalCharacter H M = (weights.map (Verma.simpleFormalCharacter H Δ)).sum)
    (μ : H →ₗ[K] K) : characterMultiplicity H Δ hM μ = (weights.count μ : ℤ) := by
  classical
  rw [characterMultiplicity_eq_list_sum H Δ hM weights hw]
  clear hw
  induction weights with
  | nil => simp
  | cons ν weights ih =>
    by_cases h : ν = μ
    · subst ν
      simp [ih,add_comm]
    · simp [h, Ne.symm h, ih]

/-- Positive actual multiplicity is exactly membership in any actual simple expansion. -/
theorem characterMultiplicity_pos_iff_mem_expansion (hM : IsInCategoryO K L H (nPos H Δ) M)
    (weights : List (H →ₗ[K] K))
    (hw : formalCharacter H M = (weights.map (Verma.simpleFormalCharacter H Δ)).sum)
    (μ : H →ₗ[K] K) : 0 < characterMultiplicity H Δ hM μ ↔ μ ∈ weights := by
  classical
  rw [characterMultiplicity_eq_count H Δ hM weights hw]
  exact_mod_cast (List.count_pos_iff (a:=μ) (l:=weights))

namespace Verma
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
attribute [local instance] lieRingModule lieModule simpleLieRingModule simpleLieModule

/-- A composition factor of a Verma module has the actual same central character. -/
theorem centralCharacter_eq_of_characterMultiplicity_pos (lam μ : H →ₗ[K] K)
    (h : 0 < characterMultiplicity H Δ (isInCategoryO H Δ lam) μ) :
    Center.centralCharacter H Δ μ = Center.centralCharacter H Δ lam := by
  obtain ⟨weights,hw,hc⟩ := exists_simple_character_sum_central H Δ lam
  exact hc μ ((characterMultiplicity_pos_iff_mem_expansion H Δ (isInCategoryO H Δ lam)
    weights hw μ).mp h)

/-- Actual composition factors are in the finite actual Weyl dot orbit. -/
theorem exists_dotAction_of_characterMultiplicity_pos (lam μ : H →ₗ[K] K)
    (h : 0 < characterMultiplicity H Δ (isInCategoryO H Δ lam) μ) :
    ∃ w : (rootSystem H).weylGroup, Center.dotAction H Δ w lam = μ :=
  (Center.centralCharacter_eq_iff_weylDotOrbit H Δ μ lam).mp
    (centralCharacter_eq_of_characterMultiplicity_pos H Δ lam μ h)

/-- An actual Verma composition label lies below its highest weight in the root order. -/
theorem weightLE_of_characterMultiplicity_pos (lam μ : H →ₗ[K] K)
    (h : 0 < characterMultiplicity H Δ (isInCategoryO H Δ lam) μ) :
    WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ lam := by
  obtain ⟨weights,hw⟩ := (isInCategoryO H Δ lam).exists_simple_character_expansion H Δ
  have hm := (characterMultiplicity_pos_iff_mem_expansion H Δ (isInCategoryO H Δ lam)
    weights hw μ).mp h
  have hsum (l : List (H →ₗ[K] K)) :
      (l.map (simpleFormalCharacter H Δ)).sum μ =
        (l.map (fun ν => simpleFormalCharacter H Δ ν μ)).sum := by
    induction l with
    | nil => rfl
    | cons ν l ih => simpa only [List.map_cons,List.sum_cons,Pi.add_apply] using congrArg (fun x => simpleFormalCharacter H Δ ν μ + x) ih
  have hterm := List.single_le_sum
    (l:=weights.map (fun ν => simpleFormalCharacter H Δ ν μ))
    (fun x hx => by
      obtain ⟨ν,hν,rfl⟩ := List.mem_map.mp hx
      exact Int.natCast_nonneg _)
    (simpleFormalCharacter H Δ μ μ) (List.mem_map.mpr ⟨μ,hm,rfl⟩)
  have he := congrFun hw μ
  rw [hsum] at he
  rw [← he] at hterm
  have hpos : 0 < BGG.formalCharacter H (Space H Δ lam) μ := by
    have ht : simpleFormalCharacter H Δ μ μ = 1 := by
      simp only [simpleFormalCharacter,simple_character_highest,Nat.cast_one]
    rw [ht] at hterm
    omega
  by_contra hn
  have hz : BGG.formalCharacter H (Space H Δ lam) μ = 0 := by
    change (weightCharacter (M:=Space H Δ lam) μ : ℤ) = 0
    rw [character_eq_zero_of_not_le H Δ lam μ hn,Nat.cast_zero]
  exact (ne_of_gt hpos) hz

/-- Away from the highest label, the maximal submodule has the whole Verma multiplicity. -/
theorem characterMultiplicity_maximal_of_ne (lam μ : H →ₗ[K] K) (hne : lam ≠ μ) :
    characterMultiplicity H Δ (isInCategoryO H Δ lam) μ =
      characterMultiplicity H Δ ((isInCategoryO H Δ lam).submodule (maximalSubmodule H Δ lam)) μ := by
  have hsum := congrArg (fun a => a μ)
    (characterMultiplicity_submodule_add_quotient H Δ (isInCategoryO H Δ lam) (maximalSubmodule H Δ lam))
  have hq : characterMultiplicity H Δ
      ((isInCategoryO H Δ lam).quotient (maximalSubmodule H Δ lam)) μ = 0 := by
    change characterMultiplicity H Δ (simpleQuotient_isInCategoryO H Δ lam) μ = 0
    rw [characterMultiplicity_simple]
    simp [Ne.symm hne]
  simpa only [Finsupp.add_apply,hq,add_zero] using hsum

end Verma
end BGG
