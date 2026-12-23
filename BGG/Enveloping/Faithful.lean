import BGG.Enveloping.Action
import Mathlib.Algebra.Lie.Semisimple.Basic

namespace BGG
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k g M : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
  [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]

/-- A faithful representation already detects injectivity of the canonical Lie map.
This is weaker than the PBW basis theorem. -/
theorem enveloping_iota_injective_of_faithful [LieModule.IsFaithful k g M] :
    Function.Injective (UniversalEnvelopingAlgebra.ι k (L := g)) := by
  intro x y hxy
  apply LieModule.IsFaithful.injective_toEnd (R := k) (L := g) (M := M)
  have hh := congrArg (UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k g M)) hxy
  simpa only [UniversalEnvelopingAlgebra.lift_ι_apply] using hh

/-- The adjoint representation suffices when the Lie algebra has trivial radical. -/
theorem enveloping_iota_injective_of_trivial_radical [LieAlgebra.HasTrivialRadical k g] :
    Function.Injective (UniversalEnvelopingAlgebra.ι k (L := g)) :=
  enveloping_iota_injective_of_faithful (M := g)

end BGG
