import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A two-dimensional algebra with a nonzero square-zero element is the
algebra of dual numbers, with that element as its infinitesimal generator. -/
noncomputable section
namespace BGG.TwoWeight
open Module
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

theorem dualNumber_finrank (K : Type*) [Field K] : finrank K (DualNumber K) = 2 := by
  let e : DualNumber K ≃ₗ[K] K × K := LinearEquiv.refl K (K × K)
  rw [e.finrank_eq,finrank_prod,finrank_self]

/-- Evaluation at the given nilpotent element. No commutativity of A is assumed. -/
def fromDualNumber (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (a : A) (ha : a * a = 0) : DualNumber K →ₐ[K] A :=
  DualNumber.lift ⟨(Algebra.ofId K A,a),ha,fun t => (Algebra.commutes t a).symm⟩

theorem fromDualNumber_apply (a : A) (ha : a * a = 0) (x : DualNumber K) :
    fromDualNumber K a ha x = algebraMap K A x.fst + algebraMap K A x.snd * a := rfl

theorem fromDualNumber_eps (a : A) (ha : a * a = 0) :
    fromDualNumber K a ha DualNumber.eps = a := by
  rw [fromDualNumber_apply,DualNumber.fst_eps,DualNumber.snd_eps,map_zero,map_one,one_mul,zero_add]

theorem fromDualNumber_injective (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (a : A) (ha : a * a = 0) (hn : a ≠ 0) : Function.Injective (fromDualNumber K a ha) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [fromDualNumber_apply] at hx
  have h := congrArg (fun v => v * a) hx
  rw [add_mul,mul_assoc,ha,mul_zero,add_zero,zero_mul,← Algebra.smul_def] at h
  have hf := (smul_eq_zero.mp h).resolve_right hn
  rw [hf,map_zero,zero_add,← Algebra.smul_def] at hx
  exact TrivSqZeroExt.ext hf ((smul_eq_zero.mp hx).resolve_right hn)

def dualNumberEquiv (h : finrank K A = 2) (a : A) (ha : a * a = 0) (hn : a ≠ 0) :
    DualNumber K ≃ₐ[K] A := by
  let : Module.Finite K A := Module.finite_of_finrank_pos (by rw [h]; decide)
  let : Module.Finite K (DualNumber K) := Module.finite_of_finrank_pos (by rw [dualNumber_finrank]; decide)
  let f := fromDualNumber K a ha
  have hi : Function.Injective f := fromDualNumber_injective K a ha hn
  have hd := (dualNumber_finrank K).trans h.symm
  exact AlgEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := f.toLinearMap)).mp hi⟩

theorem dualNumberEquiv_eps (h : finrank K A = 2) (a : A) (ha : a * a = 0) (hn : a ≠ 0) :
    dualNumberEquiv h a ha hn DualNumber.eps = a :=
  fromDualNumber_eps a ha

end BGG.TwoWeight
