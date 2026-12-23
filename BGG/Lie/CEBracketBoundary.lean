import BGG.Lie.ExteriorPowerAction
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Tactic.FinCases

/-! Low-degree Chevalley–Eilenberg boundaries in the left-module convention. -/
noncomputable section
namespace BGG.CEBracketBoundary
open scoped TensorProduct
variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The Lie bracket as an alternating form with values in the Lie algebra. -/
def bracketAlt : AlternatingMap R L L (Fin 2) where
  toFun v := ⁅v 0, v 1⁆
  map_update_add' v i x y := by
    fin_cases i <;> simp [Function.update, add_lie, lie_add]
  map_update_smul' v i c x := by
    fin_cases i <;> simp [Function.update, smul_lie, lie_smul]
  map_eq_zero_of_eq' v i j h hij := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Universal descent of the bracket to the exterior square. -/
def wedgeBracket : (⋀[R]^2 L) →ₗ[R] L :=
  exteriorPower.alternatingMapLinearEquiv bracketAlt

@[simp] theorem wedgeBracket_wedge (v : Fin 2 → L) :
    wedgeBracket (exteriorPower.ιMulti R 2 v) = ⁅v 0, v 1⁆ :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- Degree two on decomposable chains, with degree one given by the left action. -/
def boundaryTwoGenerator (x y : L) (m : M) : L ⊗[R] M :=
  y ⊗ₜ[R] ⁅x, m⁆ - x ⊗ₜ[R] ⁅y, m⁆ + ⁅x, y⁆ ⊗ₜ[R] m

theorem boundaryOne_boundaryTwoGenerator (x y : L) (m : M) :
    LieModule.toModuleHom R L M (boundaryTwoGenerator (R := R) x y m) = 0 := by
  simp only [boundaryTwoGenerator, map_add, map_sub, LieModule.toModuleHom_apply]
  rw [leibniz_lie x y m]
  abel

end BGG.CEBracketBoundary
