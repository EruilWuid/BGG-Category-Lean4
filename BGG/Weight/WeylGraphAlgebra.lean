import BGG.Weight.WeylPolynomialRootCongruence
import BGG.Weight.WeylSchubertBasis
import Mathlib.RingTheory.TensorProduct.Maps

/-! The Weyl graph congruence algebra and the characteristic evaluation map. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight WeylDimensionAlternant
open scoped TensorProduct

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "Φ" => rootSystem H
local notation "R" => ordinaryInvariants H Δ
local notation "s" => RootPairing.weylGroup.ofIdx (rootSystem H)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

/-- Polynomial tuples with matching values modulo the root line at every reflection edge. -/
def weylGraphAlgebra : Subalgebra A (W → A) where
  carrier := {f | ∀ (a : H.root) (w : W), rootLine H Δ a ∣ f w - f (s a*w)}
  mul_mem' {f g} hf hg a w := by
    change rootLine H Δ a ∣ f w*g w - f (s a*w)*g (s a*w)
    rw [show f w*g w - f (s a*w)*g (s a*w) =
      (f w-f (s a*w))*g w+f (s a*w)*(g w-g (s a*w)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hf a w) _) (dvd_mul_of_dvd_right (hg a w) _)
  add_mem' {f g} hf hg a w := by
    change rootLine H Δ a ∣ (f w+g w) - (f (s a*w)+g (s a*w))
    rw [add_sub_add_comm]
    exact dvd_add (hf a w) (hg a w)
  zero_mem' a _ := by change rootLine H Δ a ∣ (0:A)-0; simp
  one_mem' a _ := by change rootLine H Δ a ∣ (1:A)-1; simp
  algebraMap_mem' r a _ := by change rootLine H Δ a ∣ r-r; simp

local notation "G" => weylGraphAlgebra H Δ

local instance graphAlgebraOverInvariants : Algebra R G :=
  ((algebraMap A G).comp (algebraMap R A)).toAlgebra

local instance graphScalarTower : IsScalarTower R A G := IsScalarTower.of_algebraMap_eq' rfl

/-- Applying all Weyl operators to a single polynomial gives a tuple satisfying the root congruences. -/
theorem orbitTuple_mem_graph (p : A) : (fun w : W => weylAlgebraAction H Δ w p) ∈ G := by
  intro a w
  change rootLine H Δ a ∣ weylAlgebraAction H Δ w p - weylAlgebraAction H Δ (s a*w) p
  rw [weylAlgebraAction_mul,weylAlgebraAction_apply H Δ (s a)]
  exact rootLine_dvd_sub_action H Δ a _

/-- Send a polynomial to its full Weyl-action tuple. On Weyl invariants the tuple is constant. -/
def orbitTuple (p : A) : G := ⟨fun w => weylAlgebraAction H Δ w p,orbitTuple_mem_graph H Δ p⟩

def orbitTupleAlgHom : A →ₐ[R] G where
  toFun := orbitTuple H Δ
  map_zero' := Subtype.ext (funext (fun w => map_zero (weylAlgebraAction H Δ w)))
  map_one' := Subtype.ext (funext (fun w => map_one (weylAlgebraAction H Δ w)))
  map_add' p q := Subtype.ext (funext (fun w => map_add (weylAlgebraAction H Δ w) p q))
  map_mul' p q := Subtype.ext (funext (fun w => map_mul (weylAlgebraAction H Δ w) p q))
  commutes' r := by
    apply Subtype.ext
    funext w
    change weylAlgebraAction H Δ w r.val = r.val
    exact (mem_ordinaryInvariants_iff_weyl H Δ r.val).mp r.property w

/-- Evaluate the second tensor factor under the Weyl action and keep the first factor constant. -/
def graphCharacteristic : A ⊗[R] A →ₐ[A] G :=
  Algebra.TensorProduct.lift (Algebra.ofId A G) (orbitTupleAlgHom H Δ) (fun _ _ => mul_comm _ _)

theorem graphCharacteristic_tmul (p q : A) (w : W) :
    (graphCharacteristic H Δ (p ⊗ₜ[R] q)).val w = p * weylAlgebraAction H Δ w q := by
  rw [graphCharacteristic,Algebra.TensorProduct.lift_tmul]
  rfl

end BGG.Center.WeylReflectionPolynomial
