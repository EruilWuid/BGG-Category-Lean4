import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.LinearAlgebra.TensorAlgebra.Basis

/-! Unconditional ingredients for PBW. No linear independence in the quotient is asserted. -/
namespace BGG.PBW
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L I : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The tensor-word basis mapped into the enveloping algebra. These words are not yet ordered. -/
noncomputable def tensorWord (b : Basis I R L) (w : FreeMonoid I) :
    UniversalEnvelopingAlgebra R L :=
  UniversalEnvelopingAlgebra.mkAlgHom R L (b.tensorAlgebra w)

/-- All tensor words span the quotient. This requires neither PBW nor injectivity of `ι`. -/
theorem span_tensorWord (b : Basis I R L) :
    Submodule.span R (Set.range (tensorWord b)) = ⊤ := by
  let q := (UniversalEnvelopingAlgebra.mkAlgHom R L).toLinearMap
  have hq : Function.Surjective q :=
    RingCon.mkₐ_surjective (α := R) (UniversalEnvelopingAlgebra.ringCon R L)
  have hr : Set.range (tensorWord b) = q '' Set.range b.tensorAlgebra := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨b.tensorAlgebra w, ⟨w, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, rfl⟩
  rw [hr, ← Submodule.map_span, b.tensorAlgebra.span_eq, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hq

/-- The local rewriting rule, valid over any commutative base ring. -/
theorem swap (x y : L) :
    UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y =
      UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x +
        UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ := by
  have h := (UniversalEnvelopingAlgebra.ι R).map_lie x y
  change UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ =
    UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y -
      UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x at h
  rw [h, add_sub_cancel]

/-- An adjacent swap in arbitrary multiplicative context. The correction has one fewer letter. -/
theorem swap_context (a c : UniversalEnvelopingAlgebra R L) (x y : L) :
    a * (UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y) * c =
      a * (UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x) * c +
        a * UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ * c := by
  rw [swap, mul_add, add_mul]
end BGG.PBW

