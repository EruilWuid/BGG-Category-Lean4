import BGG.Verma.Weights
import BGG.Verma.SimpleQuotient

/-! The canonical irreducible quotient of the actual semisimple Verma module. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] lieRingModule lieModule
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

/-- The sum of all proper U(g)-submodules of the Verma module. -/
def maximalSubmodule : Submodule (UniversalEnvelopingAlgebra K L) (Space H Δ μ) :=
  CyclicWeight.maximalCandidate

private theorem submodule_lie_stable (Q : Submodule (UniversalEnvelopingAlgebra K L) (Space H Δ μ))
    (x : H) (m : Space H Δ μ) (hm : m ∈ Q) : ⁅x,m⁆ ∈ Q :=
  Q.smul_mem (UniversalEnvelopingAlgebra.ι K (x : L)) hm

/-- The canonical proper submodule is maximal. -/
theorem maximalSubmodule_isCoatom : IsCoatom (maximalSubmodule H Δ μ) :=
  CyclicWeight.maximalCandidate_isCoatom
    (HighestWeightQuotient.cyclic H (nPos H Δ) μ) μ
    (highestWeightSpace_eq_span H Δ μ) (submodule_lie_stable H Δ μ)
    (weightSemisimple H Δ μ) (generator_ne_zero H Δ μ)

/-- Every Verma module has a unique maximal proper U(g)-submodule. -/
theorem existsUnique_maximal :
    ∃! Q : Submodule (UniversalEnvelopingAlgebra K L) (Space H Δ μ), IsCoatom Q :=
  CyclicWeight.existsUnique_maximal
    (HighestWeightQuotient.cyclic H (nPos H Δ) μ) μ
    (highestWeightSpace_eq_span H Δ μ) (submodule_lie_stable H Δ μ)
    (weightSemisimple H Δ μ) (generator_ne_zero H Δ μ)

/-- The canonical irreducible highest-weight quotient L(μ). -/
abbrev SimpleQuotient := Space H Δ μ ⧸ maximalSubmodule H Δ μ

/-- The canonical highest-weight quotient is a nonzero simple U(g)-module. -/
theorem simpleQuotient_isSimple :
    IsSimpleModule (UniversalEnvelopingAlgebra K L) (SimpleQuotient H Δ μ) :=
  CyclicWeight.simple_quotient
    (HighestWeightQuotient.cyclic H (nPos H Δ) μ) μ
    (highestWeightSpace_eq_span H Δ μ) (submodule_lie_stable H Δ μ)
    (weightSemisimple H Δ μ) (generator_ne_zero H Δ μ)

end BGG.Verma
