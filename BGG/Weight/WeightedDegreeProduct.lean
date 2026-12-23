import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-! Cancel the powers of 1-X in a finite Hilbert numerator identity.
At X=1 both residual polynomials are nonzero. Thus both arities and
the product of generator degrees are determined. -/
set_option Elab.async false
noncomputable section
namespace BGG.WeightedMonomials
open scoped Classical
variable {J ι : Type*} (d : J → ℕ) (l : ι → ℕ)
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

open Polynomial
local notation "t" => (X : Polynomial ℤ)
local notation "q" => (1-(X : Polynomial ℤ))

theorem one_sub_X_ne : (q) ≠ 0 := by
  intro he
  have hh := congrArg (eval (0:ℤ)) he
  norm_num at hh

theorem exponent_le (p r : Polynomial ℤ) (hr : r.eval 1 ≠ 0) (m n : ℕ)
    (he : p*(q)^m = r*(q)^n) : m ≤ n := by
  by_contra! hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ m by omega)
  have he' : p*(q)^k*(q) = r := by
    apply mul_right_cancel₀ (pow_ne_zero n one_sub_X_ne)
    rw [← he,hk,pow_add,pow_succ]
    ring
  apply hr
  rw [← he',eval_mul,eval_sub,eval_X,eval_one,sub_self,mul_zero]

variable [Fintype J] [Fintype ι]

def geometricProduct : Polynomial ℤ :=
  ∏ j, ∑ k ∈ Finset.range (d j), (t)^k

theorem geometric_identity :
    geometricProduct d * (q)^Fintype.card J = ∏ j, (1-(t)^d j) := by
  rw [geometricProduct,← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => geom_sum_mul_neg (t) (d j)

theorem geometric_value : (geometricProduct d).eval 1 = ∏ j, (d j : ℤ) := by
  rw [geometricProduct,eval_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp [eval_finsetSum]

theorem arity_and_product [Nonempty ι] (hd : ∀ j, 0 < d j) (n : ℕ)
    (he : (∑ i, (t)^l i) * (q)^n = ∏ j, (1-(t)^d j)) :
    n = Fintype.card J ∧ (∏ j, d j) = Fintype.card ι ∧
      (∑ i, (t)^l i) = geometricProduct d := by
  rw [← geometric_identity] at he
  have hs : (∑ i, (t)^l i).eval 1 = (Fintype.card ι : ℤ) := by simp [eval_finsetSum]
  have hg : (geometricProduct d).eval 1 ≠ 0 := by
    rw [geometric_value]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Int.natCast_ne_zero.mpr (hd i).ne'
  have hp : (∑ i, (t)^l i).eval 1 ≠ 0 := by
    rw [hs]
    exact Int.natCast_ne_zero.mpr Fintype.card_pos.ne'
  have h := Nat.le_antisymm (exponent_le _ _ hg _ _ he) (exponent_le _ _ hp _ _ he.symm)
  rw [h] at he
  have hid := mul_right_cancel₀ (pow_ne_zero (Fintype.card J) one_sub_X_ne) he
  refine ⟨h,?_,hid⟩
  rw [hid,geometric_value] at hs
  exact_mod_cast hs

end BGG.WeightedMonomials
