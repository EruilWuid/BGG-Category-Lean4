import BGG.Jantzen.CoefficientVermaCenter

/-! The coefficient-linear enveloping endomorphisms of a coefficient Verma module are scalars. -/

noncomputable section

namespace BGG.Jantzen.CoefficientVerma

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L A : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) [CommRing A] [Algebra K A] (ξ : H →ₗ[K] A)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "E" => Space H Δ ξ
local notation "g" => generator H Δ ξ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

/-- The actual scalar of an enveloping endomorphism is its highest coefficient on the generator. -/
def endomorphismScalar (f : E →ₗ[A] E) : A := highestCoefficient H Δ ξ (f g)

theorem endomorphism_smul_generator (f : E →ₗ[A] E) (hf : ∀ a : U, ∀ x : E, f (a • x) = a • f x) :
    f g = endomorphismScalar H Δ ξ f • g := by
  have h (h : H) : UniversalEnvelopingAlgebra.ι K (h:L) • f g = ξ h • f g := by
    rw [← hf,cartan_generator,map_smul]
  obtain hc := highestWeight_eq_smul_generator H Δ ξ (f g) h
  have he := congrArg (highestCoefficient H Δ ξ) hc
  rw [map_smul,highestCoefficient_generator,smul_eq_mul,mul_one] at he
  exact hc.trans (congrArg (fun r : A => r • g) he.symm)

/-- Coefficient-linear equivariance forces the same scalar on every PBW basis vector. -/
theorem endomorphism_eq_smul_id (f : E →ₗ[A] E) (hf : ∀ a : U, ∀ x : E, f (a • x) = a • f x) :
    f = endomorphismScalar H Δ ξ f • LinearMap.id := by
  apply (monomialBasis H Δ ξ).ext
  intro w
  change f (monomialBasis H Δ ξ w) = endomorphismScalar H Δ ξ f • monomialBasis H Δ ξ w
  rw [monomialBasis_apply,hf,endomorphism_smul_generator H Δ ξ f hf,smul_comm]

theorem endomorphismScalar_smul_id (a : A) : endomorphismScalar H Δ ξ (a • LinearMap.id) = a := by
  change highestCoefficient H Δ ξ (a • g) = a
  rw [map_smul,highestCoefficient_generator,smul_eq_mul,mul_one]

end BGG.Jantzen.CoefficientVerma
