import BGG.Jantzen.DeformationOrthogonality
import BGG.Center.ShapovalovDeterminantFormula
import BGG.Weight.DotBruhat

/-! Actual nonvanishing along the rho deformation, deduced from the proved root-factor formula. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
variable {K L A : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Rho takes a strictly positive integer value on every actual positive coroot. -/
theorem rho_positive_coroot (a : H.root) (ha : Δ.IsPos a) :
    ∃ n : ℕ, 0 < n ∧ Center.rho H Δ ((rootSystem H).coroot a) = (n : K) := by
  have hr : BGG.Weight.RegularAntidominantIntegral H Δ (-(2 : K) • Center.rho H Δ) := by
    intro j
    refine ⟨1, by omega, ?_⟩
    have hj : (rootSystem H).coroot j = (generatorBasis H Δ).h' j :=
      (Subtype.ext (generatorBasis_h H Δ j)).symm
    norm_num [LinearMap.add_apply, hj, Center.rho_coroot]
  obtain ⟨n,hn,he⟩ := hr.positive_coroot H Δ a ha
  refine ⟨n,hn,?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at he
  linear_combination -he

/-- In particular, the slope of every positive-root factor on the rho line is nonzero. -/
theorem rho_positive_coroot_ne_zero (a : H.root) (ha : Δ.IsPos a) :
    Center.rho H Δ ((rootSystem H).coroot a) ≠ 0 := by
  obtain ⟨n,hn,he⟩ := rho_positive_coroot H Δ a ha
  rw [he]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)

variable [CommRing A] [Algebra K A] (μ : H →ₗ[K] K) (t : A)

/-- The actual coefficient substitution in Cartan polynomial coordinates. -/
def polynomialEvaluation : MvPolynomial Δ.support K →ₐ[K] A :=
  (cartanEvaluation H Δ μ t).comp (Center.cartanPolynomialInverse H Δ)

/-- Cartan coordinate conversion followed by substitution is the genuine deformed evaluation. -/
@[simp] theorem polynomialEvaluation_cartan (u : UniversalEnvelopingAlgebra K H) :
    polynomialEvaluation H Δ μ t (Center.cartanPolynomial H Δ u) = cartanEvaluation H Δ μ t u := by
  change cartanEvaluation H Δ μ t ((Center.cartanPolynomialEquiv H Δ).symm
    ((Center.cartanPolynomialEquiv H Δ) u)) = _
  rw [AlgEquiv.symm_apply_apply]

/-- Each actual root factor is affine on the deformation line, with its actual rho slope. -/
theorem polynomialEvaluation_rootWall (a : H.root) (r : ℕ) :
    polynomialEvaluation H Δ μ t (Center.rootWallPolynomial H Δ a r) =
      algebraMap K A ((μ + Center.rho H Δ) ((rootSystem H).coroot a) - (r : K)) +
        t * algebraMap K A (Center.rho H Δ ((rootSystem H).coroot a)) := by
  rw [Center.rootWallPolynomial, Center.affineCartanPolynomial, map_add]
  change cartanEvaluation H Δ μ t (Center.cartanPolynomialInverse H Δ
    (Center.cartanPolynomialGenerator H Δ ((rootSystem H).coroot a))) +
    polynomialEvaluation H Δ μ t (MvPolynomial.C
      (Center.rho H Δ ((rootSystem H).coroot a) - (r : K))) = _
  rw [Center.cartanPolynomialInverse_generator, cartanEvaluation_iota,
    show polynomialEvaluation H Δ μ t (MvPolynomial.C
      (Center.rho H Δ ((rootSystem H).coroot a) - (r : K))) =
      algebraMap K A (Center.rho H Δ ((rootSystem H).coroot a) - (r : K)) from
      (polynomialEvaluation H Δ μ t).commutes _]
  simp only [weight_apply, LinearMap.add_apply, map_sub, map_add]
  ring

/-- No positive-root factor vanishes identically along the actual polynomial rho line. -/
theorem polynomialEvaluation_rootWall_ne_zero (a : H.root) (ha : Δ.IsPos a) (r : ℕ) :
    polynomialEvaluation H Δ μ (Polynomial.X : Polynomial K) (Center.rootWallPolynomial H Δ a r) ≠ 0 := by
  rw [polynomialEvaluation_rootWall]
  intro he
  have hc := congrArg (fun p : Polynomial K => p.coeff 1) he
  have hz : Center.rho H Δ ((rootSystem H).coroot a) = 0 := by
    simpa using hc
  exact rho_positive_coroot_ne_zero H Δ a ha hz

/-- The same actual factors remain nonzero in K[T] localized at (T). -/
theorem localEvaluation_rootWall_ne_zero (a : H.root) (ha : Δ.IsPos a) (r : ℕ) :
    polynomialEvaluation H Δ μ (localParameter K) (Center.rootWallPolynomial H Δ a r) ≠ 0 := by
  have he : polynomialEvaluation H Δ μ (localParameter K) (Center.rootWallPolynomial H Δ a r) =
      algebraMap (Polynomial K) (LocalRing K)
        (polynomialEvaluation H Δ μ (Polynomial.X : Polynomial K) (Center.rootWallPolynomial H Δ a r)) := by
    rw [polynomialEvaluation_rootWall, polynomialEvaluation_rootWall]
    simp only [map_add, map_mul, ← IsScalarTower.algebraMap_apply K (Polynomial K) (LocalRing K)]
    rfl
  rw [he]
  exact (map_ne_zero_iff _ (IsLocalization.injective (LocalRing K)
    (parameterIdeal K).primeCompl_le_nonZeroDivisors)).mpr
      (polynomialEvaluation_rootWall_ne_zero H Δ μ a ha r)

/-- The actual root-product formula proves the local deformed determinant nonzero. -/
theorem local_cartanEvaluation_determinant_ne_zero (ν : H →ₗ[K] K) :
    cartanEvaluation H Δ μ (localParameter K) (Verma.shapovalovDeterminant H Δ ν) ≠ 0 := by
  obtain ⟨c,hc,he⟩ := Center.shapovalovDeterminant_formula_map H Δ ν
    (polynomialEvaluation H Δ μ (localParameter K))
  rw [polynomialEvaluation_cartan] at he
  rw [he]
  apply mul_ne_zero ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K (LocalRing K))).mpr hc)
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact pow_ne_zero _ (localEvaluation_rootWall_ne_zero H Δ μ i.1.val i.1.property _)

/-- The actual weight Gram determinant is the genuine evaluation of the universal determinant. -/
theorem weightMatrix_det (ν : H →ₗ[K] K) :
    (weightMatrix H Δ μ t ν).det = cartanEvaluation H Δ μ t (Verma.shapovalovDeterminant H Δ ν) := by
  letI := Center.cartanEnvelopingCommRing H Δ
  rw [weightMatrix_eq]
  exact ((cartanEvaluation H Δ μ t).map_det (Verma.shapovalovMatrix H Δ ν)).symm

/-- Every actual local finite-weight Gram matrix has nonzero determinant. -/
theorem local_weightMatrix_det_ne_zero (ν : H →ₗ[K] K) :
    (weightMatrix H Δ μ (localParameter K) ν).det ≠ 0 := by
  rw [weightMatrix_det]
  exact local_cartanEvaluation_determinant_ne_zero H Δ μ ν

/-- The actual local weight form is nondegenerate over the DVR. -/
theorem local_weightForm_nondegenerate (ν : H →ₗ[K] K) :
    (weightForm H Δ μ (localParameter K) ν).Nondegenerate :=
  (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (weightBasis H Δ μ (localParameter K) ν)).mpr
    (local_weightMatrix_det_ne_zero H Δ μ ν)

/-- Thus the true finite-weight adjoint is injective; no generic simplicity hypothesis is added. -/
theorem local_weightAdjoint_injective (ν : H →ₗ[K] K) :
    Function.Injective (weightAdjoint H Δ μ (localParameter K) ν) := by
  intro x y hxy
  have hz : weightForm H Δ μ (localParameter K) ν (x-y) = 0 := by
    change weightAdjoint H Δ μ (localParameter K) ν (x-y) = 0
    rw [map_sub, hxy, sub_self]
  apply sub_eq_zero.mp
  apply (local_weightForm_nondegenerate H Δ μ ν).1
  intro z
  exact LinearMap.congr_fun hz z

end BGG.Jantzen.Deformation
