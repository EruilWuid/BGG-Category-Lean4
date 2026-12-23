import BGG.Examples.Sl3.Matrices
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Lie.Killing

/-! Explicit eight-dimensional coordinates for the actual complex matrix Lie algebra. -/
noncomputable section
namespace BGG.Examples.Sl3
open Module LieAlgebra

/-- The standard eight PBW-ordered coefficients as an actual trace-zero matrix. -/
def fromCoordinates (z : Fin 8 → ℂ) : Algebra :=
  ⟨!![z 3, z 0, z 2; z 5, -z 3 + z 4, z 1; z 7, z 6, -z 4], by
    change Matrix.trace (!![z 3, z 0, z 2; z 5, -z 3 + z 4, z 1; z 7, z 6, -z 4] : Matrix (Fin 3) (Fin 3) ℂ) = 0
    simp [Matrix.trace, Fin.sum_univ_succ]⟩

/-- Actual coordinates in the order x_alpha,x_beta,x_gamma,h_alpha,h_beta,y_alpha,y_beta,y_gamma. -/
def coordinateEquiv : Algebra ≃ₗ[ℂ] (Fin 8 → ℂ) where
  toFun x := ![x.val 0 1, x.val 1 2, x.val 0 2, x.val 0 0,
    -x.val 2 2, x.val 1 0, x.val 2 1, x.val 2 0]
  invFun := fromCoordinates
  left_inv x := by
    have ht := trace_eq_zero x
    simp [Matrix.trace, Fin.sum_univ_succ] at ht
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fromCoordinates]; linear_combination -ht
  right_inv z := by ext i; fin_cases i <;> simp [fromCoordinates]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- The actual eight-element standard basis, obtained from proved inverse coordinates. -/
def standardBasis : Basis (Fin 8) ℂ Algebra :=
  (Pi.basisFun ℂ (Fin 8)).map coordinateEquiv.symm

/-- Coordinates with respect to the standard basis agree with the explicit matrix coordinates. -/
theorem standardBasis_repr (x : Algebra) (i : Fin 8) :
    standardBasis.repr x i = coordinateEquiv x i := by
  simp [standardBasis, Basis.map_repr]

/-- The actual matrix Lie algebra has dimension eight. -/
theorem finrank_algebra : finrank ℂ Algebra = 8 := by
  rw [finrank_eq_card_basis standardBasis]
  simp

end BGG.Examples.Sl3
