import Mathlib.Algebra.Lie.Subalgebra

namespace BGG
/-- The line spanned by one Lie element is a Lie subalgebra. -/
def lieLine {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g] (x : g) :
    LieSubalgebra k g where
  __ := Submodule.span k {x}
  lie_mem' {a b} ha hb := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hb
    simp [smul_lie, lie_smul]

end BGG

