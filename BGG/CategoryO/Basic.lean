import BGG.CategoryO.Predicates
import BGG.Enveloping.Submodules

/-!
# The three defining conditions of category O

`H` and `N` are specified Lie subalgebras, not constructions of a Cartan or
positive-root subalgebra. For nilpotent `H`, the ordinary weight condition is
an internal direct sum, by `weightSemisimple_iff_independent_and_spanning`.
-/
namespace BGG
attribute [local instance 100] LieRing.ofAssociativeRing

variable (k g : Type*) [Field k] [LieRing g] [LieAlgebra k g]
variable (H N : LieSubalgebra k g) (M : Type*)
  [AddCommGroup M] [Module k M] [Module (UniversalEnvelopingAlgebra k g) M]
  [IsScalarTower k (UniversalEnvelopingAlgebra k g) M]
  [SMulCommClass (UniversalEnvelopingAlgebra k g) k M]

/-- The standard three conditions: finite generation over U(g), ordinary
H-weight decomposition, and local finiteness for N. The Lie action is explicitly
restricted from the given enveloping algebra action. -/
def IsInCategoryO : Prop :=
  letI := lieRingModuleOfEnveloping (k := k) (g := g) (M := M)
  letI := lieModuleOfEnveloping (k := k) (g := g) (M := M)
  Module.Finite (UniversalEnvelopingAlgebra k g) M ∧
    WeightSemisimple k H M ∧ LocallyFinite k N M

variable {k g H N M}
variable {P : Type*} [AddCommGroup P] [Module k P]
  [Module (UniversalEnvelopingAlgebra k g) P]
  [IsScalarTower k (UniversalEnvelopingAlgebra k g) P]
  [SMulCommClass (UniversalEnvelopingAlgebra k g) k P]

/-- An enveloping-linear map is a morphism of the explicitly restricted Lie modules. -/
def envelopingLinearMapToLie (f : M →ₗ[UniversalEnvelopingAlgebra k g] P) :
    letI := lieRingModuleOfEnveloping (k := k) (g := g) (M := M)
    letI := lieRingModuleOfEnveloping (k := k) (g := g) (M := P)
    M →ₗ⁅k,g⁆ P := by
  letI := lieRingModuleOfEnveloping (k := k) (g := g) (M := M)
  letI := lieRingModuleOfEnveloping (k := k) (g := g) (M := P)
  exact { f.restrictScalars k with
    map_lie' := fun {x m} => f.map_smul (UniversalEnvelopingAlgebra.ι k x) m }

/-- All three defining conditions descend along a surjective enveloping-linear map. -/
theorem IsInCategoryO.of_surjective (h : IsInCategoryO k g H N M)
    (f : M →ₗ[UniversalEnvelopingAlgebra k g] P) (hf : Function.Surjective f) :
    IsInCategoryO k g H N P := by
  let := lieRingModuleOfEnveloping (k := k) (g := g) (M := M)
  let := lieModuleOfEnveloping (k := k) (g := g) (M := M)
  let := lieRingModuleOfEnveloping (k := k) (g := g) (M := P)
  let := lieModuleOfEnveloping (k := k) (g := g) (M := P)
  obtain ⟨hfin, hweight, hloc⟩ := h
  have := hfin
  exact ⟨Module.Finite.of_surjective f hf,
    hweight.of_surjective ((envelopingLinearMapToLie f).restrictLie H) hf,
    hloc.of_surjective ((envelopingLinearMapToLie f).restrictLie N) hf⟩

/-- In particular, category O is closed under quotients by U(g)-submodules. -/
theorem IsInCategoryO.quotient (h : IsInCategoryO k g H N M)
    (Q : Submodule (UniversalEnvelopingAlgebra k g) M) :
    IsInCategoryO k g H N (M ⧸ Q) :=
  h.of_surjective Q.mkQ Q.mkQ_surjective

end BGG

