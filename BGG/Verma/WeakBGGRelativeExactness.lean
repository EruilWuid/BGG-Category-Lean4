import BGG.Verma.WeakBGGRelativePBW
import BGG.Verma.WeakBGGRelativeChain
import BGG.Lie.CEFreeExactness

/-! Positive exactness of the actual weak BGG complex before block projection. -/
noncomputable section
namespace BGG.Verma.WeakBGGRelativeChain
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CEFreeExactness
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The relative chain is exact at each positive term. -/
theorem exact_at_succ (n : ℕ) :
    Function.Exact (WeakBGGRelativeBoundary.differential H Δ (n+1))
      (WeakBGGRelativeBoundary.differential H Δ n) :=
  (WeakBGGRelativePBW.exact_iff_negative H Δ n).mpr
    (freeBoundaryU_exact (finBasis K (nNeg H Δ)) n)

end BGG.Verma.WeakBGGRelativeChain
