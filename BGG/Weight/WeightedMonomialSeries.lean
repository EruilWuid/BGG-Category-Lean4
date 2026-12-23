import BGG.Weight.WeightedMonomialRecursion
import Mathlib.RingTheory.PowerSeries.Basic

/-! The Hilbert series of a finite family of weighted polynomial strings.
Multiplication by 1-X^d removes a variable of weight d. -/
set_option Elab.async false
noncomputable section
namespace BGG.WeightedMonomials
open scoped Classical
variable {J ι : Type*} (d : J → ℕ) (l : ι → ℕ)
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
open PowerSeries


def series (s : Finset J) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Nat.card (Slice d l s n) : ℤ)

theorem coeff_series (s : Finset J) (n : ℕ) :
    coeff n (series d l s) = (Nat.card (Slice d l s n) : ℤ) :=
  coeff_mk _ _

theorem series_empty [Fintype ι] :
    series d l ∅ = ∑ i, (X : PowerSeries ℤ) ^ l i := by
  ext n
  rw [coeff_series,empty_slice,map_sum,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [coeff_X_pow,Finset.sum_boole,eq_comm]

variable [Finite J] [Fintype ι] (hd : ∀ j, 0 < d j)
include hd

theorem series_insert (s : Finset J) (j : J) (hj : j ∉ s) :
    series d l (insert j s) * (1-X^d j) = series d l s := by
  ext n
  rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow',coeff_series,coeff_series,coeff_series,
    card_recurrence d l s j hj n hd]
  split_ifs <;> simp

theorem series_product (s : Finset J) :
    series d l s * ∏ j ∈ s, (1-X^d j) = ∑ i, X^l i := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,mul_one,series_empty]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj,← mul_assoc,series_insert d l hd s j hj,ih]

end BGG.WeightedMonomials
