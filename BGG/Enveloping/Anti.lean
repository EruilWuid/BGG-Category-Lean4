import BGG.Enveloping.Action
import Mathlib.Algebra.Algebra.Opposite

/-! A proved extension of Lie anti-involutions to universal enveloping algebras.
This generic construction does not assert existence of a Chevalley anti-involution. -/
noncomputable section
namespace BGG

structure LieAntiInvolution (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] where
  toLinearMap : L →ₗ[K] L
  map_lie : ∀ x y, toLinearMap ⁅x,y⁆ = ⁅toLinearMap y, toLinearMap x⁆
  involutive : Function.Involutive toLinearMap

namespace LieAntiInvolution
variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
attribute [local instance 100] LieRing.ofAssociativeRing
open MulOpposite

/-- The anti-Lie map into the opposite enveloping algebra is a Lie homomorphism. -/
def toOppositeLieHom (τ : LieAntiInvolution K L) :
    L →ₗ⁅K⁆ (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ where
  toLinearMap := (opLinearEquiv K).toLinearMap.comp
    ((UniversalEnvelopingAlgebra.ι K).toLinearMap.comp τ.toLinearMap)
  map_lie' {x y} := by
    change op (UniversalEnvelopingAlgebra.ι K (τ.toLinearMap ⁅x,y⁆)) = _
    rw [τ.map_lie, LieHom.map_lie]
    simp [LieRing.of_associative_ring_bracket, ← op_sub, ← op_mul]

/-- Universal-property extension; multiplication is reversed after taking `unop`. -/
def envelopingHom (τ : LieAntiInvolution K L) :
    UniversalEnvelopingAlgebra K L →ₐ[K] (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ :=
  UniversalEnvelopingAlgebra.lift K τ.toOppositeLieHom

@[simp] theorem envelopingHom_ι (τ : LieAntiInvolution K L) (x : L) :
    τ.envelopingHom (UniversalEnvelopingAlgebra.ι K x) =
      op (UniversalEnvelopingAlgebra.ι K (τ.toLinearMap x)) :=
  UniversalEnvelopingAlgebra.lift_ι_apply K _ x

/-- The extension is an actual involution on the underlying vector space. -/
theorem enveloping_involutive (τ : LieAntiInvolution K L) :
    Function.Involutive (fun a => unop (τ.envelopingHom a)) := by
  intro a
  apply enveloping_induction (C := fun a =>
    unop (τ.envelopingHom (unop (τ.envelopingHom a))) = a) ?_ ?_ ?_ ?_ a
  · intro r
    simp
  · intro x
    rw [envelopingHom_ι, unop_op, envelopingHom_ι, unop_op, τ.involutive x]
  · intro a b ha hb
    simp only [map_mul, unop_mul]
    rw [ha, hb]
  · intro a b ha hb
    simp only [map_add, unop_add]
    rw [ha, hb]

/-- An algebra equivalence with the opposite algebra, proved from involutivity. -/
def envelopingEquiv (τ : LieAntiInvolution K L) :
    UniversalEnvelopingAlgebra K L ≃ₐ[K] (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ :=
  AlgEquiv.ofBijective τ.envelopingHom (by
    constructor
    · intro a b hab
      exact τ.enveloping_involutive.injective (congrArg unop hab)
    · intro b
      refine ⟨unop (τ.envelopingHom (unop b)), ?_⟩
      apply unop_injective
      exact τ.enveloping_involutive (unop b))

@[simp] theorem envelopingEquiv_ι (τ : LieAntiInvolution K L) (x : L) :
    τ.envelopingEquiv (UniversalEnvelopingAlgebra.ι K x) =
      op (UniversalEnvelopingAlgebra.ι K (τ.toLinearMap x)) :=
  τ.envelopingHom_ι x

end LieAntiInvolution
end BGG

