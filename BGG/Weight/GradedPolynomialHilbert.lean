import BGG.Weight.GradedPolynomialDimensions
import BGG.Weight.WeightedMonomialSeries

/-! Equate the two Hilbert series of the polynomial ring, then clear
their denominator factors inside the formal power series ring.
The result is a polynomial identity over the integers. -/
set_option Elab.async false
noncomputable section
namespace BGG.GradedPolynomialExtension
open Module MvPolynomial
open scoped Classical
variable {K σ ι : Type*} [Field K] {A : Subalgebra K (MvPolynomial σ K)}
local notation "P" => MvPolynomial σ K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {E : Data A ι} {J : Type*} [Fintype J] (s : Selection E J)

open BGG.WeightedMonomials
variable [Fintype ι] [Fintype σ] [CharZero K]
local notation "ordinaryD" => (fun _ : σ => (1 : ℕ))
local notation "zeroShift" => (fun _ : Unit => (0 : ℕ))

theorem ordinary_count (n : ℕ) :
    Nat.card (Slice (ordinaryD) (zeroShift) Finset.univ n) = Nat.card {a : σ →₀ ℕ // a.degree = n} := by
  apply Nat.card_congr
  refine {
    toFun := fun u => ⟨u.val.1,?_⟩
    invFun := fun a => ⟨(a.val,()),Finset.subset_univ _,?_⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  · rw [Finsupp.degree_eq_weight_one]
    exact u.property.2
  · exact (show Finsupp.weight (ordinaryD) a.val = n by rw [← Finsupp.degree_eq_weight_one];exact a.property)

theorem weighted_count (n : ℕ) :
    Nat.card (Slice s.degree E.degree Finset.univ n) = finrank K (homogeneousSubmodule σ K n) := by
  rw [towerBasis_count s]
  apply Nat.card_congr
  exact {
    toFun := fun u => ⟨u.val,u.property.2⟩
    invFun := fun u => ⟨u.val,Finset.subset_univ _,u.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem series_eq :
    series s.degree E.degree Finset.univ = series (ordinaryD) (zeroShift) Finset.univ := by
  ext n
  rw [coeff_series,coeff_series,weighted_count s,ordinary_count,monomial_count]

theorem numerator_series :
    (∑ i, (PowerSeries.X : PowerSeries ℤ)^E.degree i) *
        (1-PowerSeries.X)^Fintype.card σ = ∏ j, (1-PowerSeries.X^s.degree j) := by
  have h := series_product (ordinaryD) (zeroShift) (fun _ => Nat.zero_lt_one) Finset.univ
  simp only [pow_one,Finset.prod_const,Finset.card_univ,pow_zero,Fintype.sum_unique] at h
  rw [← series_eq s] at h
  rw [← series_product s.degree E.degree s.positive, mul_right_comm,h,one_mul]

theorem numerator_polynomial :
    (∑ i, (Polynomial.X : Polynomial ℤ)^E.degree i) *
        (1-Polynomial.X)^Fintype.card σ = ∏ j, (1-Polynomial.X^s.degree j) := by
  let φ := (Polynomial.coeToPowerSeries.ringHom : Polynomial ℤ →+* PowerSeries ℤ)
  have hi : Function.Injective φ := Polynomial.coe_injective ℤ
  apply hi
  have hx : φ Polynomial.X = PowerSeries.X := Polynomial.coe_X
  simp only [map_mul,map_sum,map_prod,map_pow,map_sub,map_one,hx]
  exact numerator_series s

end BGG.GradedPolynomialExtension
