import BGG.Verma.Weights
import BGG.Weight.Character

/-! The PBW partition formula for the formal character of a Verma module. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] lieRingModule lieModule

/-- Number of ordered negative-root PBW words with a specified total root weight. -/
def negativePartition (χ : H →ₗ[K] K) : ℕ :=
  Nat.card {w : PBW.OrderedWord (finrank K (nNeg H Δ)) // negativeWordWeight H Δ w.val = χ}

theorem negativePartition_finite (χ : H →ₗ[K] K) :
    Finite {w : PBW.OrderedWord (finrank K (nNeg H Δ)) // negativeWordWeight H Δ w.val = χ} := by
  exact ((finite_negativeWordWeight_fiber H Δ χ).preimage
    (f := fun w : PBW.OrderedWord (finrank K (nNeg H Δ)) => w.val)
    Subtype.val_injective.injOn).to_subtype

/-- Character multiplicities of a Verma module count partitions of the weight difference. -/
theorem character_formula (μ χ : H →ₗ[K] K) :
    weightCharacter (M := Space H Δ μ) χ = negativePartition H Δ (χ - μ) := by
  rw [weightCharacter_eq_card_basis (monomialBasis H Δ μ) (monomialWeight H Δ μ)
    (monomialBasis_weight H Δ μ)]
  unfold negativePartition
  congr 1
  congr 1
  funext w
  apply propext
  simp only [monomialWeight, eq_sub_iff_add_eq, add_comm]

theorem character_highest (μ : H →ₗ[K] K) : weightCharacter (M := Space H Δ μ) μ = 1 :=
  highestWeightSpace_finrank H Δ μ

end BGG.Verma


