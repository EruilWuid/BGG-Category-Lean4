import BGG.Jantzen.CoefficientVermaModule
import BGG.CategoryO.StandardFiltration
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Central polynomial operators and their actual actions on coefficient Verma factors. -/

noncomputable section

namespace BGG.Jantzen.CoefficientVerma

open Module Polynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L A : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) [CommRing A] [Algebra K A]

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "T" => A ⊗[K] U
local notation "Z" => Subalgebra.center K U

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

/-- The center of the ordinary enveloping algebra maps into the center of the coefficient extension. -/
def extendedCentral (z : Z) : Subalgebra.center A T :=
  ⟨(1:A) ⊗ₜ[K] z.val, by
    rw [Subalgebra.mem_center_iff]
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [mul_zero,zero_mul]
    | tmul a b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
      exact congrArg (fun u : U => a ⊗ₜ[K] u) (Subalgebra.mem_center_iff.mp z.property b)
    | add t s ht hs => simp only [mul_add,add_mul,ht,hs]⟩

/-- Multiplication by the associative center gives actual linear endomorphisms. -/
def centerAction {R B M : Type*} [CommRing R] [Ring B] [Algebra R B]
    [AddCommGroup M] [Module B M] : Subalgebra.center R B →+* Module.End B M where
  toFun t :=
    { toFun := fun x => t.val • x
      map_add' := smul_add t.val
      map_smul' := fun b x => by
        change t.val • (b • x) = b • (t.val • x)
        rw [← mul_smul,← mul_smul,Subalgebra.mem_center_iff.mp t.property] }
  map_zero' := LinearMap.ext fun x => zero_smul B x
  map_one' := LinearMap.ext fun x => one_smul B x
  map_add' a b := LinearMap.ext fun x => add_smul a.val b.val x
  map_mul' a b := LinearMap.ext fun x => mul_smul a.val b.val x

variable {M : Type u} [AddCommGroup M] [Module (A ⊗[K] UniversalEnvelopingAlgebra K L) M]

/-- Evaluate scalar polynomials in an actual central enveloping operator. -/
def centralPolynomialAction (z : Z) : A[X] →+* Module.End T M :=
  centerAction.comp (Polynomial.aeval (extendedCentral (A := A) z)).toRingHom

theorem centralPolynomialAction_mem (z : Z) (p : A[X]) (P : Submodule T M) (x : M) (hx : x ∈ P) :
    centralPolynomialAction z p x ∈ P :=
  P.smul_mem (Polynomial.aeval (extendedCentral (A := A) z) p).val hx

/-- A monic linear polynomial acts as the central operator minus the chosen coefficient. -/
theorem centralPolynomialAction_linear (z : Z) (c : A) (x : M) :
    centralPolynomialAction z (X-C c) x = ((1:A) ⊗ₜ[K] z.val) • x-algebraMap A T c • x := by
  change ((Polynomial.aeval (extendedCentral (A := A) z) (X-C c)).val : T) • x = _
  rw [map_sub,Polynomial.aeval_X,Polynomial.aeval_C]
  exact sub_smul _ _ _

/-- The coefficient-valued central character is actual Cartan evaluation following Harish--Chandra. -/
def coefficientCentralCharacter (ξ : H →ₗ[K] A) : Z →ₐ[K] A :=
  (cartanEvaluation H Δ ξ).comp (Center.harishChandraHom H Δ)

theorem coefficientCentralCharacter_extended_smul (ξ : H →ₗ[K] A) (z : Z) (x : Space H Δ ξ) :
    ((1:A) ⊗ₜ[K] z.val) • x = algebraMap A T (coefficientCentralCharacter H Δ ξ z) • x := by
  rw [Algebra.TensorProduct.algebraMap_apply,Algebra.algebraMap_self_apply,
    CoefficientEnveloping.tmul_smul,CoefficientEnveloping.tmul_smul,one_smul,one_smul]
  exact central_smul H Δ ξ z x

/-- On an actual coefficient Verma flag the difference of the central action and
the factor's central character takes the next stage into the preceding one. -/
theorem centralPolynomialAction_lowers {Λ : Type u} (ξ : Λ → H →ₗ[K] A)
    (F : StandardFiltration (A := T) (fun w => Space H Δ (ξ w)) M)
    (z : Z) (i : Fin F.length) (x : M) (hx : x ∈ F.step (i.val+1)) :
    centralPolynomialAction z (X-C (coefficientCentralCharacter H Δ (ξ (F.label i)) z)) x ∈ F.step i.val := by
  let W := F.step (i.val+1)
  let P := (F.step i.val).comap W.subtype
  let v : W := ⟨x,hx⟩
  let e : (W ⧸ P) ≃ₗ[T] Space H Δ (ξ (F.label i)) := F.factor i
  let t : T := (1:A) ⊗ₜ[K] z.val
  let a : T := algebraMap A T (coefficientCentralCharacter H Δ (ξ (F.label i)) z)
  have h : P.mkQ (t • v-a • v) = 0 := by

    have hq : P.mkQ (t • v-a • v) = t • P.mkQ v-a • P.mkQ v := by
      simp only [map_sub,map_smul]
    have he : e (P.mkQ (t • v-a • v)) = 0 := by
      calc
        _ = e (t • P.mkQ v-a • P.mkQ v) := congrArg e hq
        _ = t • e (P.mkQ v)-a • e (P.mkQ v) :=
          (e.map_sub _ _).trans (congrArg₂ (·-·) (e.map_smul t _) (e.map_smul a _))
        _ = 0 := sub_eq_zero.mpr (coefficientCentralCharacter_extended_smul H Δ (ξ (F.label i)) z (e (P.mkQ v)))
    exact e.injective (he.trans e.map_zero.symm)
  have hv := (Submodule.Quotient.mk_eq_zero P).mp h
  rw [centralPolynomialAction_linear]
  exact hv

end BGG.Jantzen.CoefficientVerma