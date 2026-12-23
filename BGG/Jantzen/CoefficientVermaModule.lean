import BGG.Jantzen.CoefficientVermaEndomorphism
import BGG.Enveloping.CoefficientEnvelopingAction
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! Coefficient Verma modules over the actual scalar-extended enveloping algebra. -/

noncomputable section

namespace BGG.Jantzen.CoefficientVerma

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L A : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) [CommRing A] [Algebra K A] (ξ : H →ₗ[K] A)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "T" => A ⊗[K] U
local notation "E[" η "]" => Space H Δ η
local notation "g" => generator H Δ ξ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

/-- The actual coefficient Verma module carries the scalar-extended enveloping algebra action. -/
instance coefficientEnvelopingModule : Module T E[ξ] := CoefficientEnveloping.module

def moduleObject : ModuleCat T := ModuleCat.of T E[ξ]

/-- An extended-enveloping map is coefficient-linear through the left algebra factor. -/
def restrictCoefficients {η : H →ₗ[K] A} (f : E[ξ] →ₗ[T] E[η]) : E[ξ] →ₗ[A] E[η] where
  toFun := f
  map_add' := f.map_add
  map_smul' a x := by
    have h := f.map_smul (a ⊗ₜ[K] (1:U)) x
    rw [CoefficientEnveloping.tmul_smul,CoefficientEnveloping.tmul_smul,one_smul,one_smul] at h
    exact h

theorem restrictCoefficients_equivariant {η : H →ₗ[K] A} (f : E[ξ] →ₗ[T] E[η]) (a : U) (x : E[ξ]) :
    restrictCoefficients H Δ ξ f (a • x) = a • restrictCoefficients H Δ ξ f x := by
  have h := f.map_smul ((1:A) ⊗ₜ[K] a) x
  rw [CoefficientEnveloping.tmul_smul,CoefficientEnveloping.tmul_smul,one_smul,one_smul] at h
  exact h

/-- Scalar multiplication is an actual extended-enveloping endomorphism. -/
def scalarEndomorphism (a : A) : Module.End T E[ξ] where
  toFun x := a • x
  map_add' _ _ := smul_add _ _ _
  map_smul' t x := (CoefficientEnveloping.coefficient_smul_comm a t x).symm

def scalarEndomorphismHom : A →+* Module.End T E[ξ] where
  toFun := scalarEndomorphism H Δ ξ
  map_zero' := LinearMap.ext fun _ => zero_smul _ _
  map_one' := LinearMap.ext fun _ => one_smul _ _
  map_add' _ _ := LinearMap.ext fun _ => add_smul _ _ _
  map_mul' _ _ := LinearMap.ext fun _ => mul_smul _ _ _

/-- The actual endomorphism ring of a coefficient Verma module is the coefficient ring. -/
def scalarEndomorphismEquiv : A ≃+* Module.End T E[ξ] := by
  apply RingEquiv.ofBijective (scalarEndomorphismHom H Δ ξ)
  constructor
  · intro a b h
    have he : a • g = b • g := LinearMap.congr_fun h g
    have hc := congrArg (highestCoefficient H Δ ξ) he
    rw [map_smul,map_smul,highestCoefficient_generator,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hc
    exact hc
  · intro f
    let fA := restrictCoefficients H Δ ξ f
    let a := endomorphismScalar H Δ ξ fA
    refine ⟨a,LinearMap.ext (fun x => ?_)⟩
    exact (LinearMap.congr_fun (endomorphism_eq_smul_id H Δ ξ fA
      (restrictCoefficients_equivariant H Δ ξ f)) x).symm

end BGG.Jantzen.CoefficientVerma
