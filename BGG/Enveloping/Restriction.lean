import BGG.Enveloping.Action
import Mathlib.Algebra.Algebra.Tower

namespace BGG
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k g M : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
  [AddCommGroup M] [Module k M] [Module (UniversalEnvelopingAlgebra k g) M]
  [IsScalarTower k (UniversalEnvelopingAlgebra k g) M]
  [SMulCommClass (UniversalEnvelopingAlgebra k g) k M]

/-- Restrict an enveloping-algebra action along the canonical Lie morphism. -/
def restrictEnveloping : g →ₗ⁅k⁆ Module.End k M :=
  (Algebra.lsmul k k M).toLieHom.comp (UniversalEnvelopingAlgebra.ι k)

@[simp] theorem restrictEnveloping_apply (x : g) (v : M) :
    restrictEnveloping (k := k) x v = UniversalEnvelopingAlgebra.ι k x • v := rfl

end BGG
