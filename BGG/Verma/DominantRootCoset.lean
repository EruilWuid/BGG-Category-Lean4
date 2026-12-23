import BGG.Verma.NonintegralDominant
import BGG.Weight.RootCosetStabilizerTheorem
import BGG.Weight.RootCosetRhoShift

/-! Humphreys 5.1: actual embeddings for dominant arbitrary weights on the genuine coset orbit. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Weight
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Actual arbitrary dominant weights admit embeddings on the book's unshifted root-coset stabilizer orbit. -/
theorem embeds_dominant_rootCosetStabilizer_orbit (lam : H →ₗ[K] K)
    (hlam : ShiftedDominant H Δ lam) (g : (rootSystem H).Aut)
    (hg : g ∈ rootCosetStabilizer H lam) :
    Embeds H Δ (Center.dotAction H Δ g lam) lam := by
  apply embeds_dominant_integralReflection_orbit H Δ lam hlam g
  rw [integralReflectionGroup_eq_rootCosetStabilizer H,
    rootCosetStabilizer_add_rho H Δ]
  exact hg

/-- The same genuine nonintegral example expressed using actual root-lattice quotient equality. -/
theorem embeds_dominant_rootCoset_orbit (lam : H →ₗ[K] K)
    (hlam : ShiftedDominant H Δ lam) (g : (rootSystem H).Aut)
    (hg : g ∈ (rootSystem H).weylGroup)
    (hcoset : rootCosetOf H (g.weightEquiv lam) = rootCosetOf H lam) :
    Embeds H Δ (Center.dotAction H Δ g lam) lam := by
  exact embeds_dominant_rootCosetStabilizer_orbit H Δ lam hlam g
    ⟨hg,(rootCosetOf_eq_iff H _ _).mp hcoset⟩

end BGG.Verma
