import BGG.Examples.Sl4.Matrices
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Lie.Killing

noncomputable section
namespace BGG.Examples.Sl4
open Module LieAlgebra

/-- The actual matrix with three diagonal and twelve off-diagonal coordinates. -/
def fromCoordinates (z : Fin 15 → ℂ) : Algebra :=
  ⟨!![z 0,z 3,z 4,z 5; z 6,z 1,z 7,z 8; z 9,z 10,z 2,z 11; z 12,z 13,z 14,-z 0-z 1-z 2], by
    change Matrix.trace (!![z 0,z 3,z 4,z 5; z 6,z 1,z 7,z 8; z 9,z 10,z 2,z 11; z 12,z 13,z 14,-z 0-z 1-z 2] : Matrix (Fin 4) (Fin 4) ℂ) = 0
    simp [Matrix.trace, Fin.sum_univ_succ]⟩

/-- The proved coordinate equivalence for the actual trace-zero algebra. -/
def coordinateEquiv : Algebra ≃ₗ[ℂ] (Fin 15 → ℂ) where
  toFun x := ![x.val 0 0,x.val 1 1,x.val 2 2,x.val 0 1,x.val 0 2,x.val 0 3,
    x.val 1 0,x.val 1 2,x.val 1 3,x.val 2 0,x.val 2 1,x.val 2 3,x.val 3 0,x.val 3 1,x.val 3 2]
  invFun := fromCoordinates
  left_inv x := by
    have ht := trace_eq_zero x
    simp [Matrix.trace, Fin.sum_univ_succ] at ht
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fromCoordinates]; linear_combination -ht
  right_inv z := by ext i; fin_cases i <;> simp [fromCoordinates]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- The actual fifteen-element standard matrix basis. -/
def standardBasis : Basis (Fin 15) ℂ Algebra :=
  (Pi.basisFun ℂ (Fin 15)).map coordinateEquiv.symm

/-- Standard coordinates agree with matrix coordinates. -/
theorem standardBasis_repr (x : Algebra) (i : Fin 15) :
    standardBasis.repr x i = coordinateEquiv x i := by
  simp [standardBasis, Basis.map_repr]

/-- The actual complex trace-zero algebra has dimension fifteen. -/
theorem finrank_algebra : finrank ℂ Algebra = 15 := by
  rw [finrank_eq_card_basis standardBasis]
  simp

end BGG.Examples.Sl4
