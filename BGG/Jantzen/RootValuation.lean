import BGG.Jantzen.DeformationNondegeneracy
import BGG.Jantzen.ResidueComparison

/-! Exact local valuations of the true Shapovalov root factors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular IsDiscreteValuationRing
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
local notation "R" => LocalRing K

/-- The valuation of a finite product is the sum of its valuations. -/
theorem local_addVal_prod {I : Type*} (s : Finset I) (f : I → R) :
    addVal R (∏ i ∈ s, f i) = ∑ i ∈ s, addVal R (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, addVal_mul, ih]

/-- The residue of a root factor is its actual shifted coroot wall equation. -/
theorem localEval_rootWall (a : H.root) (r : ℕ) :
    localEval K (polynomialEvaluation H Δ μ (localParameter K) (Center.rootWallPolynomial H Δ a r)) =
      (μ + Center.rho H Δ) ((rootSystem H).coroot a) - (r : K) := by
  rw [polynomialEvaluation_rootWall]
  simp only [map_add, map_mul, localEval_parameter, zero_mul, add_zero, AlgHom.commutes, Algebra.algebraMap_self_apply]

/-- Each positive-root factor has valuation one on its wall and zero off that wall. -/
theorem local_rootWall_addVal (a : H.root) (ha : Δ.IsPos a) (r : ℕ) :
    addVal R (polynomialEvaluation H Δ μ (localParameter K) (Center.rootWallPolynomial H Δ a r)) =
      if (μ + Center.rho H Δ) ((rootSystem H).coroot a) = (r : K) then 1 else 0 := by
  by_cases he : (μ + Center.rho H Δ) ((rootSystem H).coroot a) = (r : K)
  · rw [if_pos he, polynomialEvaluation_rootWall, he, sub_self, map_zero, zero_add, addVal_mul,
      addVal_uniformizer (localParameter_irreducible K)]
    have hu : IsUnit (algebraMap K R (Center.rho H Δ ((rootSystem H).coroot a))) :=
      (isUnit_iff_ne_zero.mpr (rho_positive_coroot_ne_zero H Δ a ha)).map (algebraMap K R)
    rw [addVal_eq_zero_iff.mpr hu, add_zero]
  · rw [if_neg he]
    apply addVal_eq_zero_iff.mpr
    apply isUnit_of_map_unit (localEval K).toRingHom
    apply isUnit_iff_ne_zero.mpr
    change localEval K (polynomialEvaluation H Δ μ (localParameter K) (Center.rootWallPolynomial H Δ a r)) ≠ 0
    rw [localEval_rootWall]
    exact sub_ne_zero.mpr he

/-- The valuation of the actual weight Gram determinant is the finite sum of exactly the wall multiplicities. -/
theorem local_weightMatrix_addVal (ν : H →ₗ[K] K) :
    addVal R (weightMatrix H Δ μ (localParameter K) ν).det =
      ((∑ i : Center.RootFactorIndex H Δ ν,
        if (μ + Center.rho H Δ) ((rootSystem H).coroot i.1.val) = ((i.2.val+1 : ℕ) : K)
        then Center.rootFactorExponent H Δ ν i else 0 : ℕ) : ℕ∞) := by
  obtain ⟨c,hc,he⟩ := Center.shapovalovDeterminant_formula_map H Δ ν
    (polynomialEvaluation H Δ μ (localParameter K))
  rw [polynomialEvaluation_cartan] at he
  rw [weightMatrix_det, he, addVal_mul,
    addVal_eq_zero_iff.mpr ((isUnit_iff_ne_zero.mpr hc).map (algebraMap K R)), zero_add,
    local_addVal_prod]
  simp_rw [addVal_pow, local_rootWall_addVal H Δ μ _ (Subtype.property _) ]
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp

end BGG.Jantzen.Deformation


