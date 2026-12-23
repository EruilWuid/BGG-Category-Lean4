import BGG.Verma.UniformWallCongruence
import BGG.Center.ShapovalovFactorProduct

/-! The second proof of §§5.8–5.9, using the unipotent congruence built from
the uniform elements of §4.12. No corank estimate is needed for divisibility. -/
set_option Elab.async false
noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [IsAlgClosed K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000


theorem shapovalov_factor_divides_via_uniform_elements (ν : Wt) :
    shapovalovFactorProduct H Δ ν ∣ cartanPolynomial H Δ (Verma.shapovalovDeterminant H Δ ν) := by
  apply shapovalovFactorProduct_dvd_of_factorPowers
  intro i
  exact Verma.root_wall_power_via_uniform_element H Δ ν i.1.val i.1.property
    (i.2.val+1) (Nat.zero_lt_succ _)

theorem shapovalov_formula_via_uniform_elements (ν : Wt) :
    ∃ c : K, c ≠ 0 ∧
      cartanPolynomial H Δ (Verma.shapovalovDeterminant H Δ ν) =
        MvPolynomial.C c * shapovalovFactorProduct H Δ ν := by
  apply eq_C_mul_of_dvd_of_degree_le
    (shapovalovDeterminant_polynomial_ne_zero H Δ ν)
    (shapovalovFactorProduct_ne_zero H Δ ν)
    (shapovalov_factor_divides_via_uniform_elements H Δ ν)
  rw [shapovalovFactorProduct_totalDegree]
  exact shapovalovDeterminant_totalDegree H Δ ν

end BGG.Center
