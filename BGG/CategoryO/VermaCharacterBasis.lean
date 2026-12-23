import BGG.CategoryO.CharacterLattice
import BGG.CategoryO.CharacterCentralExpansion
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Order.WellFoundedSet

/-! Finite unitriangular inversion between Verma and simple formal characters. -/
noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Center
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- A constituent in a nonnegative character sum is bounded coefficientwise by that sum. -/
theorem simpleFormalCharacter_le_sum (weights : List (H →ₗ[K] K))
    {ν : H →ₗ[K] K} (hν : ν ∈ weights) :
    Verma.simpleFormalCharacter H Δ ν ≤
      (weights.map (Verma.simpleFormalCharacter H Δ)).sum := by
  apply List.single_le_sum _ _ (List.mem_map.mpr ⟨ν,hν,rfl⟩)
  intro f hf
  obtain ⟨μ,hμ,rfl⟩ := List.mem_map.mp hf
  intro χ
  exact Int.natCast_nonneg _

/-- A Verma character is its simple head plus finitely many strictly lower,
centrally linked simple characters. -/
theorem Verma.exists_lower_simple_character_expansion (μ : H →ₗ[K] K) :
    ∃ weights : List (H →ₗ[K] K),
      Verma.formalCharacter H Δ μ = Verma.simpleFormalCharacter H Δ μ +
        (weights.map (Verma.simpleFormalCharacter H Δ)).sum ∧
      ∀ ν ∈ weights,
        WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) ν μ ∧
        ν ≠ μ ∧ centralCharacter H Δ ν = centralCharacter H Δ μ := by
  let : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
  let Q := Verma.maximalSubmodule H Δ μ
  have hO := Verma.isInCategoryO H Δ μ
  have hQ := IsInCategoryO.submodule hO Q
  have hc : ∀ z (v : Q), z.val • v = centralCharacter H Δ μ z • v :=
    fun z v => Subtype.ext (central_smul H Δ μ z v.val)
  obtain ⟨weights,hw,hcw⟩ := hQ.exists_simple_character_sum_central H Δ
    (centralCharacter H Δ μ) hc
  have he : Verma.formalCharacter H Δ μ = BGG.formalCharacter H Q +
      Verma.simpleFormalCharacter H Δ μ :=
    hO.formalCharacter_submodule_add_quotient H Δ Q
  refine ⟨weights, ?_, ?_⟩
  · rw [←hw, he, add_comm]
  · intro ν hν
    have hle := simpleFormalCharacter_le_sum H Δ weights hν
    rw [←hw] at hle
    have hνone : (1 : ℤ) ≤ BGG.formalCharacter H Q ν := by
      simpa only [Verma.simpleFormalCharacter, Verma.simple_character_highest, Nat.cast_one] using hle ν
    have hbound : WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) ν μ := by
      by_contra hn
      have heν := congrFun he ν
      have hsnon : (0 : ℤ) ≤ Verma.simpleFormalCharacter H Δ μ ν := Int.natCast_nonneg _
      simp only [Pi.add_apply, Verma.formalCharacter,
        Verma.character_eq_zero_of_not_le H Δ μ ν hn, Nat.cast_zero] at heν
      omega
    have hne : ν ≠ μ := by
      intro hνμ
      subst ν
      have heμ := congrFun he μ
      simp only [Pi.add_apply, Verma.formalCharacter, Verma.simpleFormalCharacter,
        Verma.character_highest, Verma.simple_character_highest, Nat.cast_one] at heμ
      omega
    exact ⟨hbound,hne,hcw ν hν⟩

/-- Every simple character is a finite integer combination of Verma characters. -/
theorem Verma.simpleFormalCharacter_mem_verma_span (μ : H →ₗ[K] K) :
    Verma.simpleFormalCharacter H Δ μ ∈
      Submodule.span ℤ (Set.range (Verma.formalCharacter H Δ)) := by
  classical
  let := rootWeightOrder Δ
  let S := {ν : H →ₗ[K] K | centralCharacter H Δ ν = centralCharacter H Δ μ}
  have hS : S.Finite := by
    exact centralCharacter_fiber_finite H Δ (harishChandraInvariantHom_surjective H Δ) μ
  have hμ : μ ∈ S := rfl
  apply hS.isWF.induction hμ
  intro ν hν ih
  obtain ⟨weights,he,hw⟩ := Verma.exists_lower_simple_character_expansion H Δ ν
  have hsum : (weights.map (Verma.simpleFormalCharacter H Δ)).sum ∈
      Submodule.span ℤ (Set.range (Verma.formalCharacter H Δ)) := by
    have hall : ∀ ξ ∈ weights, Verma.simpleFormalCharacter H Δ ξ ∈
        Submodule.span ℤ (Set.range (Verma.formalCharacter H Δ)) := by
      intro ξ hξ
      obtain ⟨hle,hne,hc⟩ := hw ξ hξ
      exact ih ξ (hc.trans hν) (lt_of_le_of_ne hle hne)
    clear he hw
    induction weights with
    | nil => exact Submodule.zero_mem _
    | cons ξ l hil =>
      exact Submodule.add_mem _ (hall ξ List.mem_cons_self)
        (hil (fun ζ hζ => hall ζ (List.mem_cons_of_mem ξ hζ)))
  have hνmem : Verma.formalCharacter H Δ ν ∈
      Submodule.span ℤ (Set.range (Verma.formalCharacter H Δ)) :=
    Submodule.subset_span (Set.mem_range_self ν)
  rw [he] at hνmem
  exact (Submodule.add_mem_iff_left _ hsum).mp hνmem

/-- Verma and irreducible characters span the same integer lattice X₀. -/
theorem Verma.verma_span_eq_characterLattice :
    Submodule.span ℤ (Set.range (Verma.formalCharacter H Δ)) = characterLattice H Δ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨μ,rfl⟩
    exact (Verma.isInCategoryO H Δ μ).formalCharacter_mem_characterLattice H Δ
  · apply Submodule.span_le.mpr
    rintro f ⟨μ,rfl⟩
    exact Verma.simpleFormalCharacter_mem_verma_span H Δ μ

/-- Verma characters form the second actual integer basis of X₀. -/
def vermaCharacterBasis : Basis (H →ₗ[K] K) ℤ (characterLattice H Δ) :=
  (Basis.span (Verma.formalCharacter_linearIndependent H Δ)).map
    (LinearEquiv.ofEq _ _ (Verma.verma_span_eq_characterLattice H Δ))

@[simp] theorem vermaCharacterBasis_val (μ : H →ₗ[K] K) :
    (vermaCharacterBasis H Δ μ).val = Verma.formalCharacter H Δ μ := by
  simp [vermaCharacterBasis]

end BGG


