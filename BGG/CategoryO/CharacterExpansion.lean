import BGG.CategoryO.Character
import BGG.CategoryO.Simple
import BGG.CategoryO.Subobjects
import BGG.CategoryO.FiniteLengthTheorem
import BGG.Verma.CharacterTranslation
import Mathlib.RingTheory.FiniteLength

/-! Finite-length character expansion and its cone-bounded support. -/
noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
universe uK uL uM
variable {K : Type uK} {L : Type uL} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- A finite-length object has a finite sum of irreducible characters, with
nonnegative integral multiplicities represented by repeated entries in a list. -/
theorem IsInCategoryO.exists_simple_character_sum
    {M : Type uM} [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
    (hO : IsInCategoryO K L H (nPos H Δ) M)
    (hFL : IsFiniteLength (UniversalEnvelopingAlgebra K L) M) :
    ∃ weights : List (H →ₗ[K] K),
      formalCharacter H M = (weights.map (Verma.simpleFormalCharacter H Δ)).sum := by
  let : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
  have aux : ∀ {N : Type uM} [AddCommGroup N] [Module (UniversalEnvelopingAlgebra K L) N],
      IsFiniteLength (UniversalEnvelopingAlgebra K L) N →
      ∀ [Module K N] [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
        [SMulCommClass (UniversalEnvelopingAlgebra K L) K N],
      IsInCategoryO K L H (nPos H Δ) N →
      ∃ weights : List (H →ₗ[K] K),
        formalCharacter H N = (weights.map (Verma.simpleFormalCharacter H Δ)).sum := by
    intro N _ _ hN
    induction hN with
    | of_subsingleton =>
      intro _ _ _ hN
      exact ⟨[], (hN.formalCharacter_eq_zero_iff H Δ).mpr inferInstance⟩
    | @of_simple_quotient N _ _ Q _ hQ ih =>
      intro _ _ _ hN
      obtain ⟨weights, hw⟩ := ih (IsInCategoryO.submodule hN Q)
      obtain ⟨μ, ⟨e⟩⟩ := (IsInCategoryO.quotient hN Q).exists_simpleQuotient_equiv H Δ
      refine ⟨weights ++ [μ], ?_⟩
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rw [←hw, IsInCategoryO.formalCharacter_submodule_add_quotient H Δ hN Q,
        formalCharacter_eq_of_equiv e]
      rfl
  exact aux hFL hO

/-- Irreducible highest-weight characters have support in one downward root cone. -/
theorem Verma.simpleFormalCharacter_boundedSupport (μ : H →ₗ[K] K) :
    BoundedSupport (K := K) (fun i : Δ.support => (rootSystem H).root i)
      (Verma.simpleFormalCharacter H Δ μ) := by
  classical
  refine ⟨{μ}, ?_⟩
  intro χ hχ
  refine ⟨μ, Finset.mem_singleton_self _, ?_⟩
  by_contra hn
  exact hχ (by simp only [Verma.simpleFormalCharacter,
    Verma.simple_character_eq_zero_of_not_le H Δ μ χ hn, Nat.cast_zero])

/-- Finite sums of cone-bounded characters are cone bounded. -/
theorem BoundedSupport.list_sum {V I : Type*} [AddCommGroup V] [Module K V]
    {α : I → V} (l : List (V → ℤ)) (hl : ∀ f ∈ l, BoundedSupport (K := K) α f) :
    BoundedSupport (K := K) α l.sum := by
  induction l with
  | nil => exact BoundedSupport.zero
  | cons f l ih =>
    exact (hl f (List.mem_cons_self)).add (ih (fun g hg => hl g (List.mem_cons_of_mem f hg)))

/-- Characters of finite-length objects of O lie in the full formal-character ring X. -/
theorem IsInCategoryO.formalCharacter_boundedSupport_of_finiteLength
    {M : Type uM} [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
    (hO : IsInCategoryO K L H (nPos H Δ) M)
    (hFL : IsFiniteLength (UniversalEnvelopingAlgebra K L) M) :
    BoundedSupport (K := K) (fun i : Δ.support => (rootSystem H).root i)
      (formalCharacter H M) := by
  obtain ⟨weights, hw⟩ := hO.exists_simple_character_sum H Δ hFL
  rw [hw]
  apply BoundedSupport.list_sum
  intro f hf
  obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hf
  exact Verma.simpleFormalCharacter_boundedSupport H Δ μ

/-- Unconditional finite irreducible expansion for every object of O. -/
theorem IsInCategoryO.exists_simple_character_expansion
    {M : Type uM} [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
    (hO : IsInCategoryO K L H (nPos H Δ) M) :
    ∃ weights : List (H →ₗ[K] K),
      formalCharacter H M = (weights.map (Verma.simpleFormalCharacter H Δ)).sum :=
  hO.exists_simple_character_sum H Δ (hO.isFiniteLength H Δ)

/-- Every actual object of category O has a character in X. -/
theorem IsInCategoryO.formalCharacter_boundedSupport
    {M : Type uM} [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
    (hO : IsInCategoryO K L H (nPos H Δ) M) :
    BoundedSupport (K := K) (fun i : Δ.support => (rootSystem H).root i)
      (formalCharacter H M) :=
  hO.formalCharacter_boundedSupport_of_finiteLength H Δ (hO.isFiniteLength H Δ)

end BGG


