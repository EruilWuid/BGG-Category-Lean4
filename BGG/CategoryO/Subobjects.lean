import BGG.CategoryO.WeightSubmodule

/-!
# Subobjects of category O

O2 and O3 pass to subrepresentations. O1 is supplied explicitly as finite
generation. The Noetherian-ring corollary keeps that additional dependency visible.
-/

namespace BGG
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k g M P : Type*} [Field k] [LieRing g] [LieAlgebra k g]
  {H N : LieSubalgebra k g} [LieRing.IsNilpotent H]
  [AddCommGroup M] [Module k M] [Module (UniversalEnvelopingAlgebra k g) M]
  [IsScalarTower k (UniversalEnvelopingAlgebra k g) M]
  [SMulCommClass (UniversalEnvelopingAlgebra k g) k M]
  [AddCommGroup P] [Module k P] [Module (UniversalEnvelopingAlgebra k g) P]
  [IsScalarTower k (UniversalEnvelopingAlgebra k g) P]
  [SMulCommClass (UniversalEnvelopingAlgebra k g) k P]

/-- A finitely generated subrepresentation of an object of O satisfies O1-O3. -/
theorem IsInCategoryO.of_injective_of_finite (h : IsInCategoryO k g H N P)
    [Module.Finite (UniversalEnvelopingAlgebra k g) M]
    (f : M →ₗ[UniversalEnvelopingAlgebra k g] P) (hf : Function.Injective f) :
    IsInCategoryO k g H N M := by
  let := lieRingModuleOfEnveloping (k := k) (g := g) (M := M)
  let := lieModuleOfEnveloping (k := k) (g := g) (M := M)
  let := lieRingModuleOfEnveloping (k := k) (g := g) (M := P)
  let := lieModuleOfEnveloping (k := k) (g := g) (M := P)
  exact ⟨inferInstance,
    h.2.1.of_injective ((envelopingLinearMapToLie f).restrictLie H) hf,
    h.2.2.of_injective ((envelopingLinearMapToLie f).restrictLie N) hf⟩

/-- Closure under a submodule whose finite generation has been established. -/
theorem IsInCategoryO.submodule_of_fg (h : IsInCategoryO k g H N M)
    (Q : Submodule (UniversalEnvelopingAlgebra k g) M) (hQ : Q.FG) :
    IsInCategoryO k g H N Q := by
  let : Module.Finite (UniversalEnvelopingAlgebra k g) Q := Module.Finite.iff_fg.mpr hQ
  exact h.of_injective_of_finite Q.subtype Q.subtype_injective

/-- When U(g) is Noetherian, every submodule of an object of O lies in O.
No Noetherian instance for U(g) is asserted here. -/
theorem IsInCategoryO.submodule [IsNoetherianRing (UniversalEnvelopingAlgebra k g)]
    (h : IsInCategoryO k g H N M)
    (Q : Submodule (UniversalEnvelopingAlgebra k g) M) : IsInCategoryO k g H N Q := by
  let : Module.Finite (UniversalEnvelopingAlgebra k g) M := h.1
  exact h.submodule_of_fg Q (IsNoetherian.noetherian Q)

end BGG

