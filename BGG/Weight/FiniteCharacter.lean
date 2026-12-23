import BGG.Weight.FormalRing
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! The finite character ring and its faithful inclusion into bounded characters. -/

noncomputable section
namespace BGG.FiniteCharacter

open AddMonoidAlgebra
open scoped Classical
variable {V K : Type*} [Field K]

/-- The exponential at one weight in the integral group ring. -/
def exp (μ : V) : AddMonoidAlgebra ℤ V := single μ 1

@[simp] theorem exp_zero [AddCommGroup V] : exp (0 : V) = 1 := rfl

theorem exp_mul [AddCommGroup V] (μ ν : V) : exp μ * exp ν = exp (μ + ν) := by
  rw [exp,exp,single_mul_single,one_mul]
  rfl

/-- Evaluate a finite integral character against any function on the weight group. -/
def pair (f : V → K) : AddMonoidAlgebra ℤ V →+ K :=
  liftNC (Int.castRingHom K).toAddMonoidHom (fun x => f x.toAdd)

@[simp] theorem pair_single (f : V → K) (μ : V) (z : ℤ) :
    pair f (single μ z) = (z : K) * f μ :=
  liftNC_single _ _ _ _

@[simp] theorem pair_exp (f : V → K) (μ : V) : pair f (exp μ) = f μ := by
  rw [exp,pair_single,Int.cast_one,one_mul]

section Inclusion
variable {I : Type*} [AddCommGroup V] [CharZero K] [Module K V] {α : I → V} (hα : LinearIndependent K α)
local notation "X" => FormalCharacter (K := K) α

/-- The group algebra of finite characters maps into the formal character ring. -/
def toFormal : letI := FormalCharacter.commRing hα; AddMonoidAlgebra ℤ V →+* X := by
  letI := FormalCharacter.commRing hα
  exact (AddMonoidAlgebra.lift ℤ X V
    { toFun := fun x => FormalCharacter.exponential x.toAdd
      map_one' := rfl
      map_mul' := fun x y => (FormalCharacter.exponential_mul x.toAdd y.toAdd).symm }).toRingHom

@[simp] theorem toFormal_exp (μ : V) :
    toFormal hα (exp μ) = FormalCharacter.exponential μ := by
  simp [toFormal,exp]
  rfl

/-- The inclusion preserves every coefficient. -/
theorem toFormal_apply (a : AddMonoidAlgebra ℤ V) (μ : V) :
    (toFormal hα a).val μ = a.coeff μ := by
  let c : X →+ ℤ := { toFun := fun x => x.val μ, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change c (toFormal hα a) = a.coeff μ
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,coeff_add,Finsupp.add_apply]
  | single ν z =>
    have hs : single ν z = z • exp ν := by
      have h := map_zsmul (singleAddHom (R := ℤ) ν) z (1 : ℤ)
      rw [zsmul_eq_mul,mul_one] at h
      exact h
    rw [hs,map_zsmul,map_zsmul,toFormal_exp,zsmul_eq_mul,← hs]
    change z * weightDelta ν μ = _
    simp [weightDelta, Finsupp.single_apply, eq_comm]

/-- Identities of finite characters can be checked in the bounded convolution ring. -/
theorem toFormal_injective : Function.Injective (toFormal hα) := by
  intro a b hab
  apply AddMonoidAlgebra.coeff_injective
  ext μ
  rw [← toFormal_apply hα, ← toFormal_apply hα, hab]

end Inclusion
end BGG.FiniteCharacter
