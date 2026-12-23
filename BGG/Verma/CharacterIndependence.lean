import BGG.Verma.Character
import BGG.Verma.SimpleCharacter
import BGG.Weight.TriangularFamily

/-! Linear independence of Verma and irreducible formal characters. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] lieRingModule lieModule simpleLieRingModule simpleLieModule

/-- The integer-valued formal character of a Verma module. -/
def formalCharacter (μ : H →ₗ[K] K) : (H →ₗ[K] K) → ℤ :=
  fun χ => weightCharacter (M := Space H Δ μ) χ

/-- The integer-valued formal character of the irreducible highest-weight quotient. -/
def simpleFormalCharacter (μ : H →ₗ[K] K) : (H →ₗ[K] K) → ℤ :=
  fun χ => weightCharacter (M := SimpleQuotient H Δ μ) χ

theorem character_eq_zero_of_not_le (μ χ : H →ₗ[K] K)
    (hχ : ¬ WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) χ μ) :
    weightCharacter (M := Space H Δ μ) χ = 0 := by
  have he : (LieModule.weightSpace (Space H Δ μ) χ).toSubmodule = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    by_contra hn
    exact hχ (weight_le_highest H Δ μ hv hn)
  change finrank K (LieModule.weightSpace (Space H Δ μ) χ).toSubmodule = 0
  rw [he, finrank_bot]

/-- Distinct irreducible highest weights have linearly independent formal characters. -/
theorem simpleFormalCharacter_linearIndependent :
    LinearIndependent ℤ (simpleFormalCharacter H Δ) := by
  let := rootWeightOrder Δ
  apply linearIndependent_of_unitriangular
  · intro μ
    simp only [simpleFormalCharacter, simple_character_highest, Nat.cast_one]
  · intro μ χ hχ
    simp only [simpleFormalCharacter, simple_character_eq_zero_of_not_le H Δ μ χ hχ,
      Nat.cast_zero]

/-- Verma characters are also linearly independent. -/
theorem formalCharacter_linearIndependent : LinearIndependent ℤ (formalCharacter H Δ) := by
  let := rootWeightOrder Δ
  apply linearIndependent_of_unitriangular
  · intro μ
    simp only [formalCharacter, character_highest, Nat.cast_one]
  · intro μ χ hχ
    simp only [formalCharacter, character_eq_zero_of_not_le H Δ μ χ hχ, Nat.cast_zero]

end BGG.Verma
