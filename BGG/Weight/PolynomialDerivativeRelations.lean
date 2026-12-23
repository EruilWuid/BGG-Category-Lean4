import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic

/-! A substitution in characteristic zero is injective when its kernel
is stable under each partial derivative. We include the multivariate
chain rule used in the application. -/
set_option Elab.async false
noncomputable section
namespace BGG.PolynomialDerivativeRelations
open MvPolynomial
open scoped Classical
variable {K I J : Type*} [Field K] (f : J → MvPolynomial I K)
set_option maxHeartbeats 1800000

theorem chain [Fintype J] (p : MvPolynomial J K) (i : I) :
    pderiv i (aeval f p) = ∑ j, aeval f (pderiv j p) * pderiv i (f j) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C,pderiv_C,map_zero,zero_mul,Finset.sum_const_zero]
    exact pderiv_C
  | add p q hp hq =>
    simp only [map_add,hp,hq,add_mul,Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul,aeval_X,pderiv_mul,hp,map_add,add_mul,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    · rw [Finset.sum_eq_single j]
      · rw [pderiv_X_self,map_one,mul_one]
      · intro k _ hk
        rw [pderiv_X_of_ne hk.symm,map_zero,mul_zero,zero_mul]
      · simp

theorem derivative_degree (p : MvPolynomial J K) (j : J) :
    (pderiv j p).totalDegree ≤ p.totalDegree - 1 := by
  apply Finset.sup_le
  intro d hd
  have he : (pderiv j p).coeff d ≠ 0 := (mem_support_iff.mp hd)
  rw [coeff_pderiv] at he
  have hc : d + Finsupp.single j 1 ∈ p.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul he)
  have ht : (d + Finsupp.single j 1).degree ≤ p.totalDegree := le_totalDegree hc
  rw [map_add,Finsupp.degree_single] at ht
  change d.degree ≤ p.totalDegree - 1
  omega

variable [CharZero K]

theorem constant_of_pderiv_zero (p : MvPolynomial J K) (h : ∀ j, pderiv j p = 0) :
    p = C (p.coeff 0) := by
  ext d
  by_cases hd : d = 0
  · simp [hd]
  obtain ⟨j,hj⟩ := DFunLike.ne_iff.mp hd
  change d j ≠ 0 at hj
  let a := d - Finsupp.single j 1
  have he : (pderiv j p).coeff a = 0 := by rw [h];rfl
  rw [coeff_pderiv,Finsupp.sub_add_single_one_cancel hj] at he
  have hz := (mul_eq_zero.mp he).resolve_right (Nat.cast_add_one_ne_zero (a j))
  simpa [hd,Ne.symm hd] using hz

theorem substitution_injective
    (h : ∀ p : MvPolynomial J K, aeval f p = 0 → ∀ j, aeval f (pderiv j p) = 0) :
    Function.Injective (aeval f : MvPolynomial J K →ₐ[K] MvPolynomial I K) := by
  have aux (n : ℕ) : ∀ p : MvPolynomial J K, p.totalDegree ≤ n → aeval f p = 0 → p = 0 := by
    induction n with
    | zero =>
      intro p hp he
      have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)
      rw [hc,aeval_C] at he
      have ht : C (p.coeff 0) = (0:MvPolynomial I K) := he
      have h0 : p.coeff 0 = 0 := by simpa using congrArg constantCoeff ht
      rw [hc,h0,map_zero]
    | succ n ih =>
      intro p hp he
      have hz (j : J) : pderiv j p = 0 :=
        ih _ ((derivative_degree p j).trans (by omega)) (h p he j)
      have hc := constant_of_pderiv_zero p hz
      rw [hc,aeval_C] at he
      have ht : C (p.coeff 0) = (0:MvPolynomial I K) := he
      have h0 : p.coeff 0 = 0 := by simpa using congrArg constantCoeff ht
      rw [hc,h0,map_zero]
  intro p q he
  exact sub_eq_zero.mp (aux _ (p-q) le_rfl (by rw [map_sub,he,sub_self]))

end BGG.PolynomialDerivativeRelations
