import BGG.Center.ShapovalovFactorProduct
import BGG.Center.RootWallDivisibility

/-! The actual Shapovalov determinant formula, with nonzero scalar and exact degree. -/
noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular MvPolynomial
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Every actual finite positive-root factor, with its exact partition exponent, divides the determinant. -/
theorem shapovalovFactorProduct_dvd_determinant (ν : H →ₗ[K] K) :
    shapovalovFactorProduct H Δ ν ∣ cartanPolynomial H Δ (Verma.shapovalovDeterminant H Δ ν) := by
  apply shapovalovFactorProduct_dvd_of_factorPowers
  intro i
  exact rootWallPolynomial_pow_dvd_shapovalovDeterminant H Δ ν i.1.val i.1.property
    (i.2.val+1) (Nat.zero_lt_succ _)

/-- Humphreys 5.8: the actual determinant equals the actual root product times a nonzero scalar. -/
theorem shapovalovDeterminant_formula (ν : H →ₗ[K] K) :
    ∃ c : K, c ≠ 0 ∧
      cartanPolynomial H Δ (Verma.shapovalovDeterminant H Δ ν) =
        C c * shapovalovFactorProduct H Δ ν := by
  apply eq_C_mul_of_dvd_of_degree_le
    (shapovalovDeterminant_polynomial_ne_zero H Δ ν)
    (shapovalovFactorProduct_ne_zero H Δ ν)
    (shapovalovFactorProduct_dvd_determinant H Δ ν)
  rw [shapovalovFactorProduct_totalDegree]
  exact shapovalovDeterminant_totalDegree H Δ ν

/-- The upper bound in the actual PBW degree calculation is attained. -/
theorem shapovalovDeterminant_totalDegree_eq (ν : H →ₗ[K] K) :
    (cartanPolynomial H Δ (Verma.shapovalovDeterminant H Δ ν)).totalDegree =
      Verma.partitionDegreeBound H Δ ν := by
  obtain ⟨c,hc,he⟩ := shapovalovDeterminant_formula H Δ ν
  rw [he,totalDegree_mul_of_isDomain (by simpa using hc)
    (shapovalovFactorProduct_ne_zero H Δ ν),totalDegree_C,zero_add,
    shapovalovFactorProduct_totalDegree]

/-- The same formula after arbitrary coefficient-algebra specialization. -/
theorem shapovalovDeterminant_formula_map {A : Type*} [CommRing A] [Algebra K A]
    (ν : H →ₗ[K] K) (f : MvPolynomial Δ.support K →ₐ[K] A) :
    ∃ c : K, c ≠ 0 ∧
      f (cartanPolynomial H Δ (Verma.shapovalovDeterminant H Δ ν)) =
        algebraMap K A c * ∏ i : RootFactorIndex H Δ ν,
          f (rootWallPolynomial H Δ i.1.val (i.2.val+1)) ^ rootFactorExponent H Δ ν i := by
  obtain ⟨c,hc,he⟩ := shapovalovDeterminant_formula H Δ ν
  refine ⟨c,hc,?_⟩
  rw [he,map_mul,show f (C c) = algebraMap K A c from f.commutes c,
    shapovalovFactorProduct,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact map_pow f _ _

end BGG.Center
