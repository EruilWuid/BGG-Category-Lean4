import BGG.Enveloping.Filtration
import Mathlib.Data.Set.Finite.List
import Mathlib.RingTheory.Finiteness.Basic

/-! Finiteness and adjoint stability of the word filtration. -/
noncomputable section
namespace BGG.PBW
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L I : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A finite Lie basis gives a finite module in every bounded word degree. -/
theorem wordFiltration_finite [Finite I] (b : Basis I R L) (d : ℕ) :
    Module.Finite R (wordFiltration b d) := by
  have he : {x | ∃ w : List I, w.length ≤ d ∧ word b w = x} =
      word b '' {w : List I | w.length ≤ d} := by
    ext x
    rfl
  change Module.Finite R (Submodule.span R _)
  rw [he]
  exact Module.Finite.span_of_finite R ((List.finite_length_le I d).image (word b))

/-- Each Lie generator has filtration degree at most one. -/
theorem iota_mem_wordFiltration (b : Basis I R L) (x : L) :
    UniversalEnvelopingAlgebra.ι R x ∈ wordFiltration b 1 := by
  apply basis_map_mem b (UniversalEnvelopingAlgebra.ι R).toLinearMap (wordFiltration b 1)
  intro i
  simpa using word_mem_filtration b [i] le_rfl

/-- The adjoint action preserves every bounded word-degree piece. -/
theorem adjoint_mem_wordFiltration (b : Basis I R L) (d : ℕ) (x : L)
    {u : UniversalEnvelopingAlgebra R L} (hu : u ∈ wordFiltration b d) :
    UniversalEnvelopingAlgebra.ι R x * u - u * UniversalEnvelopingAlgebra.ι R x ∈
      wordFiltration b d :=
  commutator_mem_wordFiltration b (by omega) (iota_mem_wordFiltration b x) hu

end BGG.PBW

