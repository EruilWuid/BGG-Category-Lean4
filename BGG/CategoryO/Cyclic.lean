import BGG.Enveloping.Span
import BGG.CategoryO.Predicates

/-!
# Local finiteness via enveloping-algebra cyclic subspaces

This identifies the existing Lie-theoretic O3 predicate with finite dimensionality
of U(g)-cyclic subspaces. For a specified positive subalgebra N, instantiate g with N.
-/
namespace BGG
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k g M : Type*} [Field k] [LieRing g] [LieAlgebra k g]
  [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]

/-- Finite dimensionality of a Lie span equals that of the corresponding
restricted enveloping-algebra span. -/
theorem finite_lieSpan_iff_finite_envelopingSpan (s : Set M) :
    letI := envelopingModule (LieModule.toEnd k g M)
    letI := envelopingModule_isScalarTower (LieModule.toEnd k g M)
    Module.Finite k (LieSubmodule.lieSpan k g s) ↔
      Module.Finite k
        ((Submodule.span (UniversalEnvelopingAlgebra k g) s).restrictScalars k) := by
  let := envelopingModule (LieModule.toEnd k g M)
  let := envelopingModule_isScalarTower (LieModule.toEnd k g M)
  change Module.Finite k (LieSubmodule.lieSpan k g s).toSubmodule ↔ _
  rw [lieSpan_eq_envelopingSpan]

/-- Local finiteness is equivalent to every U(g)-cyclic subspace being
finite dimensional over k. The U(g)-action is the extension of the given Lie action. -/
theorem locallyFinite_iff_finite_enveloping_cyclic :
    letI := envelopingModule (LieModule.toEnd k g M)
    letI := envelopingModule_isScalarTower (LieModule.toEnd k g M)
    LocallyFinite k g M ↔ ∀ m : M, Module.Finite k
      ((Submodule.span (UniversalEnvelopingAlgebra k g) ({m} : Set M)).restrictScalars k) := by
  let := envelopingModule (LieModule.toEnd k g M)
  let := envelopingModule_isScalarTower (LieModule.toEnd k g M)
  exact forall_congr' (fun m => finite_lieSpan_iff_finite_envelopingSpan ({m} : Set M))

end BGG
