import BGG.Center.RootWallFactors
import BGG.Verma.RootPartitionIndex
import BGG.Center.ShapovalovDeterminantDegree
import Mathlib.RingTheory.Coprime.Lemmas

/-! The finite actual root-factor product, its degree, and the final algebraic comparison step. -/
noncomputable section
set_option maxHeartbeats 800000
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular MvPolynomial
open scoped Classical

/-- Exact degree additivity for a finite product of nonzero polynomials. -/
theorem totalDegree_prod_eq_sum {K σ I : Type*} [Field K]
    (s : Finset I) (f : I → MvPolynomial σ K) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      totalDegree_mul_of_isDomain (hf i (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- Exact degree of a power of a nonzero polynomial. -/
theorem totalDegree_pow_eq {K σ : Type*} [Field K] (p : MvPolynomial σ K)
    (hp : p ≠ 0) (n : ℕ) : (p ^ n).totalDegree = n * p.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hp) hp, ih, Nat.succ_mul]

/-- A nonzero polynomial divisible by a product of equal or larger degree differs only by a scalar. -/
theorem eq_C_mul_of_dvd_of_degree_le {K σ : Type*} [Field K]
    {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdvd : q ∣ p) (hdeg : p.totalDegree ≤ q.totalDegree) :
    ∃ c : K, c ≠ 0 ∧ p = C c * q := by
  obtain ⟨s,rfl⟩ := hdvd
  have hs : s ≠ 0 := by intro hz; exact hp (by rw [hz,mul_zero])
  have hsd : s.totalDegree = 0 := by
    rw [totalDegree_mul_of_isDomain hq hs] at hdeg
    omega
  refine ⟨s.coeff 0, ?_, ?_⟩
  · intro hc
    apply hs
    rw [totalDegree_eq_zero_iff_eq_C.mp hsd,hc,map_zero]
  · rw [← totalDegree_eq_zero_iff_eq_C.mp hsd, mul_comm]

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The finite positive-root and positive-integer factor labels for a weight fiber. -/
abbrev RootFactorIndex (ν : H →ₗ[K] K) :=
  {a : H.root // Δ.IsPos a} × Fin (Verma.partitionDegreeBound H Δ ν)

/-- Actual Kostant partition multiplicity of a root factor, in the negative-weight convention. -/
def rootFactorExponent (ν : H →ₗ[K] K) (i : RootFactorIndex H Δ ν) : ℕ :=
  Verma.negativePartition H Δ (ν + ((i.2.val+1 : ℕ) : K) • (rootSystem H).root i.1.val)

/-- The finite actual root-factor product predicted by the determinant formula. -/
def shapovalovFactorProduct (ν : H →ₗ[K] K) : MvPolynomial Δ.support K :=
  ∏ i : RootFactorIndex H Δ ν,
    rootWallPolynomial H Δ i.1.val (i.2.val+1) ^ rootFactorExponent H Δ ν i

/-- The finite root-factor product is nonzero. -/
theorem shapovalovFactorProduct_ne_zero (ν : H →ₗ[K] K) :
    shapovalovFactorProduct H Δ ν ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact pow_ne_zero _ (rootWallPolynomial_prime H Δ _ _).ne_zero

/-- Its exact degree is the PBW length sum already bounding the actual determinant. -/
theorem shapovalovFactorProduct_totalDegree (ν : H →ₗ[K] K) :
    (shapovalovFactorProduct H Δ ν).totalDegree = Verma.partitionDegreeBound H Δ ν := by
  rw [shapovalovFactorProduct, totalDegree_prod_eq_sum]
  · simp_rw [totalDegree_pow_eq _ (rootWallPolynomial_prime H Δ _ _).ne_zero,
      rootWallPolynomial_totalDegree, mul_one]
    rw [Fintype.sum_prod_type]
    change (∑ a : {a : H.root // Δ.IsPos a},
      ∑ r : Fin (Verma.partitionDegreeBound H Δ ν),
        Verma.negativePartition H Δ (ν + ((r.val+1 : ℕ) : K) • (rootSystem H).root a.val)) = _
    calc
      _ = ∑ a : {a : H.root // Δ.IsPos a}, ∑ r ∈ Finset.range (Verma.partitionDegreeBound H Δ ν),
          Verma.negativePartition H Δ (ν + ((r+1 : ℕ) : K) • (rootSystem H).root a.val) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact Fin.sum_univ_eq_sum_range (fun r : ℕ =>
          Verma.negativePartition H Δ (ν + ((r+1 : ℕ) : K) • (rootSystem H).root a.val)) _
      _ = _ := (Verma.partitionDegreeBound_eq_positive_roots H Δ ν).symm
  · intro i hi
    exact pow_ne_zero _ (rootWallPolynomial_prime H Δ _ _).ne_zero

/-- Distinct actual labels give relatively prime powers, including zero partition exponents. -/
theorem rootFactorPowers_pairwise (ν : H →ₗ[K] K) :
    Pairwise (fun i j : RootFactorIndex H Δ ν => IsRelPrime
      (rootWallPolynomial H Δ i.1.val (i.2.val+1) ^ rootFactorExponent H Δ ν i)
      (rootWallPolynomial H Δ j.1.val (j.2.val+1) ^ rootFactorExponent H Δ ν j)) := by
  intro i j hij
  apply IsRelPrime.pow
  intro d hdi hdj
  rcases (rootWallPolynomial_irreducible H Δ i.1.val (i.2.val+1)).dvd_iff.mp hdi with hu | ha
  · exact hu
  · have hd := ha.dvd.trans hdj
    have hassoc := (rootWallPolynomial_irreducible H Δ i.1.val (i.2.val+1)).associated_of_dvd
      (rootWallPolynomial_irreducible H Δ j.1.val (j.2.val+1)) hd
    obtain ⟨haeq,hreq⟩ := (rootWallPolynomial_associated_iff H Δ _ _ i.1.property j.1.property _ _).mp hassoc
    apply (hij (Prod.ext (Subtype.ext haeq) (Fin.ext (Nat.add_right_cancel hreq)))).elim

/-- Once each actual factor power divides a polynomial, their full finite product divides it. -/
theorem shapovalovFactorProduct_dvd_of_factorPowers (ν : H →ₗ[K] K)
    (p : MvPolynomial Δ.support K)
    (hp : ∀ i : RootFactorIndex H Δ ν,
      rootWallPolynomial H Δ i.1.val (i.2.val+1) ^ rootFactorExponent H Δ ν i ∣ p) :
    shapovalovFactorProduct H Δ ν ∣ p :=
  Fintype.prod_dvd_of_isRelPrime (rootFactorPowers_pairwise H Δ ν) hp

end BGG.Center
