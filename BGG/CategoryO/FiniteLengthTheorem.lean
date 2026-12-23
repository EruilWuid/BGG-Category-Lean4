import BGG.Center.Surjective
import BGG.CategoryO.FiniteLengthOfHC

noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Center
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Equal central characters are exactly Weyl dot linkage. -/
theorem Center.centralCharacter_eq_iff_weylDotOrbit (μ ν : H →ₗ[K] K) :
    centralCharacter H Δ μ = centralCharacter H Δ ν ↔
      ∃ g : (rootSystem H).weylGroup, dotAction H Δ g ν = μ := by
  constructor
  · exact weylDotOrbit_of_centralCharacter_eq H Δ
      (harishChandraInvariantHom_surjective H Δ) μ ν
  · rintro ⟨g,rfl⟩
    exact AlgHom.ext (centralCharacter_weyl_dotAction H Δ g ν)

variable [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- Every object of category O has finite length, with no HC hypothesis. -/
theorem IsInCategoryO.isFiniteLength
    (hO : IsInCategoryO K L H (nPos H Δ) M) :
    IsFiniteLength (UniversalEnvelopingAlgebra K L) M :=
  hO.isFiniteLength_of_harishChandra_surjective H Δ
    (harishChandraInvariantHom_surjective H Δ)

end BGG
