import BGG.Weight.FormalRing
import BGG.Verma.CharacterIndependence

/-! Translation and convolution formulas for actual Verma characters. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] lieRingModule lieModule

/-- The Kostant partition function, extended by zero outside the negative root cone. -/
def partitionCharacter : (H →ₗ[K] K) → ℤ := fun χ => negativePartition H Δ χ

theorem formalCharacter_translation (μ χ : H →ₗ[K] K) :
    formalCharacter H Δ μ χ = partitionCharacter H Δ (χ-μ) := by
  simp only [formalCharacter, partitionCharacter, character_formula]

/-- The actual Verma character belongs to the space of cone-bounded formal characters. -/
theorem formalCharacter_boundedSupport (μ : H →ₗ[K] K) :
    BoundedSupport (K := K) (fun i : Δ.support => (rootSystem H).root i)
      (formalCharacter H Δ μ) := by
  classical
  refine ⟨{μ}, ?_⟩
  intro χ hχ
  refine ⟨μ, Finset.mem_singleton_self _, ?_⟩
  by_contra hn
  exact hχ (by simp only [formalCharacter, character_eq_zero_of_not_le H Δ μ χ hn, Nat.cast_zero])

/-- The partition function is exactly the Verma character at zero. -/
theorem formalCharacter_zero : formalCharacter H Δ 0 = partitionCharacter H Δ := by
  funext χ
  simpa only [sub_zero] using formalCharacter_translation H Δ 0 χ

theorem partitionCharacter_boundedSupport :
    BoundedSupport (K := K) (fun i : Δ.support => (rootSystem H).root i)
      (partitionCharacter H Δ) := by
  rw [←formalCharacter_zero]
  exact formalCharacter_boundedSupport H Δ 0

/-- The book's formula ch M(μ) = p * e(μ), with no finite-support hypothesis. -/
theorem formalCharacter_eq_partition_convolution (μ : H →ₗ[K] K) :
    formalCharacter H Δ μ = convolution (partitionCharacter H Δ) (weightDelta μ) := by
  funext χ
  rw [convolution_weightDelta]
  exact formalCharacter_translation H Δ μ χ

/-- Packaging a Verma character as an element of the full formal-character space. -/
def characterElement (μ : H →ₗ[K] K) :
    FormalCharacter (K := K) (fun i : Δ.support => (rootSystem H).root i) :=
  ⟨formalCharacter H Δ μ, formalCharacter_boundedSupport H Δ μ⟩

def partitionElement :
    FormalCharacter (K := K) (fun i : Δ.support => (rootSystem H).root i) :=
  ⟨partitionCharacter H Δ, partitionCharacter_boundedSupport H Δ⟩

/-- The same identity inside the convolution ring X. -/
theorem characterElement_eq_partition_mul (μ : H →ₗ[K] K) :
    characterElement H Δ μ = partitionElement H Δ * FormalCharacter.exponential μ :=
  Subtype.ext (formalCharacter_eq_partition_convolution H Δ μ)

/-- The root-system instance of the formal-character commutative ring. -/
@[instance_reducible] def characterRing :
    CommRing (FormalCharacter (K := K) (fun i : Δ.support => (rootSystem H).root i)) :=
  FormalCharacter.commRing Δ.linearIndepOn_root

end BGG.Verma

