import BGG.Weight.FiniteCharacter

/-! Finite differences of character moments. Each factor 1 - e(a) kills one
degree. At the first possible nonzero degree a translation has no effect. -/

noncomputable section
namespace BGG.FiniteCharacter

open AddMonoidAlgebra Finset
open scoped Classical

variable {K V I J : Type*} [Field K] [AddCommGroup V]
variable (l : I → V →+ K) (ρ : V)

/-- Test a finite character against a product of shifted linear functions. -/
def moment (s : Finset I) : AddMonoidAlgebra ℤ V →+ K :=
  pair fun μ => ∏ i ∈ s, l i (μ + ρ)

@[simp] theorem moment_exp (s : Finset I) (μ : V) :
    moment l ρ s (exp μ) = ∏ i ∈ s, l i (μ + ρ) :=
  pair_exp _ _

/-- Expand the moment of a translate by selecting the factors evaluated on the shift. -/
theorem moment_translate (s : Finset I) (a : V) (c : AddMonoidAlgebra ℤ V) :
    moment l ρ s (c * exp a) =
      ∑ t ∈ s.powerset, moment l ρ t c * ∏ i ∈ s \ t, l i a := by
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [add_mul,map_add,hc,hd,sum_add_distrib]
  | single μ z =>
    simp only [moment,exp,single_mul_single,mul_one,pair_single]
    rw [add_right_comm μ a ρ]
    simp only [map_add]
    rw [prod_add,Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm

/-- If every proper subproduct gives zero, the surviving moment is translation invariant. -/
theorem moment_translate_of_lower_zero (s : Finset I) (a : V) (c : AddMonoidAlgebra ℤ V)
    (h : ∀ t : Finset I, t ⊂ s → moment l ρ t c = 0) :
    moment l ρ s (c * exp a) = moment l ρ s c := by
  rw [moment_translate,Finset.sum_eq_single_of_mem s (Finset.mem_powerset.mpr (Finset.Subset.refl _))]
  · simp
  · intro t ht hne
    rw [h t (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp ht,hne⟩),zero_mul]

/-- A product of more differences than linear factors has vanishing moment. -/
theorem moment_difference_vanish (a : J → V) (u : Finset J) (s : Finset I)
    (h : s.card < u.card) :
    moment l ρ s (∏ j ∈ u, (1 - exp (a j))) = 0 := by
  induction u using Finset.induction_on generalizing s with
  | empty => simp at h
  | @insert j u hj ih =>
    rw [Finset.card_insert_of_notMem hj] at h
    rw [Finset.prod_insert hj,mul_comm,mul_sub,mul_one,map_sub,sub_eq_zero]
    symm
    apply moment_translate_of_lower_zero
    intro t ht
    exact ih t (lt_of_lt_of_le (Finset.card_lt_card ht) (Nat.le_of_lt_succ h))

/-- At equal cardinalities the moment of a product of differences is unchanged
by multiplying by any one exponential. -/
theorem moment_difference_translate (a : J → V) (u : Finset J) (s : Finset I)
    (h : s.card = u.card) (μ : V) :
    moment l ρ s ((∏ j ∈ u, (1 - exp (a j))) * exp μ) =
      moment l ρ s (∏ j ∈ u, (1 - exp (a j))) := by
  apply moment_translate_of_lower_zero
  intro t ht
  exact moment_difference_vanish l ρ a u t ((Finset.card_lt_card ht).trans_eq h)

/-- Multiplication by the character of a weight basis scales the critical
moment by the dimension, including for the empty basis. -/
theorem moment_difference_mul_basis (a : J → V) (u : Finset J) (s : Finset I)
    (h : s.card = u.card) {d : ℕ} (χ : Fin d → V) :
    moment l ρ s ((∑ i, exp (χ i)) * ∏ j ∈ u, (1 - exp (a j))) =
      (d : K) * moment l ρ s (∏ j ∈ u, (1 - exp (a j))) := by
  rw [mul_comm,Finset.mul_sum,map_sum]
  simp only [moment_difference_translate l ρ a u s h,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

end BGG.FiniteCharacter
