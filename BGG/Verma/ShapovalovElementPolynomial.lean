import BGG.Enveloping.NilpotentOre
import BGG.Enveloping.Domain
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Fixed-cutoff polynomial division for the Shapovalov induction.
The division exponent used in the linear retraction is fixed, although the powers
in the Verma embedding identity vary with the weight. -/
noncomputable section
namespace BGG.Verma
open Finset Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing

section Binomial
variable (K : Type*) [Field K] [CharZero K]

/-- The polynomial binomial coefficient `binom(X,j)`. -/
def binomialPolynomial (j : ℕ) : K[X] :=
  C ((j.factorial : K)⁻¹) * descPochhammer K j

/-- Its values at natural numbers are the usual binomial coefficients. -/
theorem binomialPolynomial_eval (j n : ℕ) :
    (binomialPolynomial K j).eval (n : K) = (n.choose j : K) := by
  rw [binomialPolynomial, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div]
  rw [div_eq_mul_inv, mul_comm]

end Binomial

section Division
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The noncommutative binomial expansion indexed by adjoint degree. -/
theorem pow_mul_inner_ad_range (x u : A) (n : ℕ) :
    x ^ n * u = ∑ j ∈ range (n + 1), (n.choose j : K) •
      ((LieAlgebra.ad K A x ^ j) u * x ^ (n - j)) := by
  rw [BGG.Enveloping.pow_mul_eq_sum_inner_ad (K := K)]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simpa only [Prod.fst_swap, Prod.snd_swap, Nat.cast_smul_eq_nsmul] using
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j i => n.choose i • ((LieAlgebra.ad K A x ^ j) u * x ^ i)) n).trans
      (sum_congr rfl (fun j hj => by
        rw [Nat.choose_symm (by have hh := mem_range.mp hj; omega : j ≤ n)]))

/-- A nilpotence bound makes the number of summands independent of the exponent. -/
theorem pow_mul_inner_ad_truncated (x u : A) (k n : ℕ)
    (hk : (LieAlgebra.ad K A x ^ k) u = 0) (hkn : k ≤ n + 1) :
    x ^ n * u = ∑ j ∈ range k, (n.choose j : K) •
      ((LieAlgebra.ad K A x ^ j) u * x ^ (n - j)) := by
  rw [pow_mul_inner_ad_range (K := K)]
  symm
  apply sum_subset (range_mono hkn)
  intro j hj hjk
  rw [BGG.Enveloping.end_pow_apply_eq_zero_of_le _ hk (by simpa using hjk),
    zero_mul, smul_zero]

/-- Clearing only a fixed number of rightmost powers leaves a fixed finite sum. -/
theorem pow_mul_inner_ad_fixed_tail (x u : A) (k n : ℕ)
    (hk : (LieAlgebra.ad K A x ^ k) u = 0) (hkn : k ≤ n) :
    x ^ n * u =
      (∑ j ∈ range k, (n.choose j : K) •
        ((LieAlgebra.ad K A x ^ j) u * x ^ (k - j))) * x ^ (n - k) := by
  rw [pow_mul_inner_ad_truncated (K := K) x u k n hk (by omega), sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [smul_mul_assoc, mul_assoc, ← pow_add]
  have hjk := mem_range.mp hj
  have hn : n - j = k - j + (n - k) := by omega
  rw [hn]

variable [NoZeroDivisors A]

/-- A linear retraction of multiplication by a fixed right-hand power. -/
def fixedRightDivision (x : A) (m : ℕ) : A →ₗ[K] A :=
  (LinearMap.mulRight K (x ^ m)).leftInverse

/-- The retraction is exact on elements divisible by that power. -/
theorem fixedRightDivision_mul (x : A) (hx : x ≠ 0) (m : ℕ) (u : A) :
    fixedRightDivision (K := K) x m (u * x ^ m) = u := by
  apply LinearMap.leftInverse_apply_of_inj
  apply LinearMap.ker_eq_bot.mpr
  intro a b hab
  exact mul_right_cancel₀ (pow_ne_zero _ hx) hab

/-- Variable right division is recovered from one fixed linear retraction.
This is the algebraic polynomiality step in Humphreys 4.13. -/
theorem quotient_eq_fixed_right_division (x : A) (hx : x ≠ 0) (u y : A)
    (k d q : ℕ) (hk : (LieAlgebra.ad K A x ^ k) u = 0)
    (hdk : d ≤ k) (hkq : k ≤ q)
    (hy : y * x ^ q = x ^ (q + d) * u) :
    y = ∑ j ∈ range k, ((q + d).choose j : K) •
      fixedRightDivision (K := K) x (k - d)
        ((LieAlgebra.ad K A x ^ j) u * x ^ (k - j)) := by
  let v := ∑ j ∈ range k, ((q + d).choose j : K) •
    ((LieAlgebra.ad K A x ^ j) u * x ^ (k - j))
  have he : y * x ^ (k - d) = v := by
    apply mul_right_cancel₀ (pow_ne_zero (q + d - k) hx)
    rw [mul_assoc, ← pow_add]
    have hn : k - d + (q + d - k) = q := by omega
    rw [hn, hy]
    exact pow_mul_inner_ad_fixed_tail (K := K) x u k (q+d) hk (by omega)
  rw [← fixedRightDivision_mul (K := K) x hx (k-d) y, he]
  simp only [v, map_sum, map_smul]

variable [CharZero K]

/-- Every linear coordinate of the varying quotient is given by a single polynomial. -/
def quotientCoefficientPolynomial (x u : A) (ell : A →ₗ[K] K) (k d : ℕ) : K[X] :=
  ∑ j ∈ range k, (binomialPolynomial K j).comp (X + C (d : K)) *
    C (ell (fixedRightDivision (K := K) x (k - d)
      ((LieAlgebra.ad K A x ^ j) u * x ^ (k - j))))

/-- Specialization of that polynomial recovers the actual quotient coordinate. -/
theorem quotientCoefficientPolynomial_eval (x : A) (hx : x ≠ 0) (u y : A)
    (ell : A →ₗ[K] K) (k d q : ℕ)
    (hk : (LieAlgebra.ad K A x ^ k) u = 0) (hdk : d ≤ k) (hkq : k ≤ q)
    (hy : y * x ^ q = x ^ (q + d) * u) :
    (quotientCoefficientPolynomial x u ell k d).eval (q : K) = ell y := by
  rw [quotient_eq_fixed_right_division (K := K) x hx u y k d q hk hdk hkq hy]
  simp only [quotientCoefficientPolynomial, eval_finsetSum, eval_mul, eval_comp,
    eval_add, eval_X, eval_C, ← Nat.cast_add, binomialPolynomial_eval, map_sum,
    map_smul, smul_eq_mul]

section PolynomialFamily
variable {σ ι : Type*}

/-- The finite polynomial family produced by fixed right division.
`Q` is the polynomial giving the varying exponent q, while `p i` are the
coefficients of the already constructed lower-root element. -/
def quotientFamilyCoefficient (x : A) (u : ι → A) (ell : A →ₗ[K] K)
    (S : Finset ι) (p : ι → MvPolynomial σ K) (Q : MvPolynomial σ K)
    (k d : ℕ) : MvPolynomial σ K :=
  ∑ j ∈ range k, ∑ i ∈ S,
    Polynomial.aeval (Q + MvPolynomial.C (d : K)) (binomialPolynomial K j) * p i *
      MvPolynomial.C (ell (fixedRightDivision (K := K) x (k - d)
        ((LieAlgebra.ad K A x ^ j) (u i) * x ^ (k - j))))

/-- Polynomial division works uniformly when the dividend itself varies polynomially. -/
theorem quotientFamilyCoefficient_specialize (x : A) (hx : x ≠ 0)
    (u : ι → A) (ell : A →ₗ[K] K) (S : Finset ι)
    (p : ι → MvPolynomial σ K) (Q : MvPolynomial σ K) (k d : ℕ)
    (hk : ∀ i ∈ S, (LieAlgebra.ad K A x ^ k) (u i) = 0) (hdk : d ≤ k)
    (lam : σ → K) (q : ℕ) (hq : MvPolynomial.aeval lam Q = (q : K))
    (hkq : k ≤ q) (y : A)
    (hy : y * x ^ q = x ^ (q + d) * ∑ i ∈ S, (MvPolynomial.aeval lam (p i)) • u i) :
    MvPolynomial.aeval lam (quotientFamilyCoefficient x u ell S p Q k d) = ell y := by
  have hz : (LieAlgebra.ad K A x ^ k)
      (∑ i ∈ S, (MvPolynomial.aeval lam (p i)) • u i) = 0 := by
    simp only [map_sum, map_smul]
    exact sum_eq_zero (fun i hi => by rw [hk i hi, smul_zero])
  rw [quotient_eq_fixed_right_division (K := K) x hx _ y k d q hz hdk hkq hy]
  have hb (j : ℕ) : MvPolynomial.aeval lam
      (Polynomial.aeval (Q + MvPolynomial.C (d : K)) (binomialPolynomial K j)) =
      ((q + d).choose j : K) := by
    rw [← Polynomial.aeval_algHom_apply, map_add, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hq,
      ← Nat.cast_add]
    exact binomialPolynomial_eval K j (q+d)
  simp only [quotientFamilyCoefficient, map_sum, map_mul, hb,
    MvPolynomial.aeval_C, map_smul, sum_mul, smul_mul_assoc, smul_sum, smul_smul,
    smul_eq_mul, mul_assoc, Algebra.algebraMap_self, RingHom.id_apply]

end PolynomialFamily
end Division

section Enveloping
variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [LieRing.IsNilpotent L]

/-- A finite family in a nilpotent enveloping algebra has a single adjoint cutoff,
chosen at least as large as the fixed root-string displacement. -/
theorem enveloping_family_ad_cutoff (x : L) (S : Finset ι)
    (u : ι → UniversalEnvelopingAlgebra K L) (d : ℕ) :
    ∃ k : ℕ, d ≤ k ∧ ∀ i ∈ S,
      (LieAlgebra.ad K (UniversalEnvelopingAlgebra K L)
        (UniversalEnvelopingAlgebra.ι K x) ^ k) (u i) = 0 := by
  classical
  choose t ht using (fun i => BGG.Enveloping.inner_ad_iota_locally_nilpotent x (u i))
  refine ⟨d + S.sup t, Nat.le_add_right _ _, ?_⟩
  intro i hi
  exact BGG.Enveloping.end_pow_apply_eq_zero_of_le _ (ht i)
    ((Finset.le_sup hi).trans (Nat.le_add_left _ _))

end Enveloping
end BGG.Verma




