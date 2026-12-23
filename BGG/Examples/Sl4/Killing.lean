import BGG.Examples.Sl4.Coordinates
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Lie.Weights.RootSystem

/-! Actual Killing form and semisimplicity of the complex four by four trace-zero algebra. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
noncomputable section
namespace BGG.Examples.Sl4
open Module LieAlgebra

/-- The standard basis vector is the matrix reconstructed from its unit coordinate vector. -/
theorem standardBasis_apply (i : Fin 15) :
    standardBasis i = fromCoordinates (Pi.single i 1) := by
  simp [standardBasis, coordinateEquiv, Pi.basisFun_apply]

/-- The Killing form is computed by actual fifteen-dimensional adjoint matrices. -/
theorem killingForm_eq_trace (x y : Algebra) :
    killingForm ℂ Algebra x y = 8 * Matrix.trace (x.val * y.val) := by
  have hcalc : killingForm ℂ Algebra x y =
      8 * Matrix.trace (x.val * y.val) - 2 * Matrix.trace x.val * Matrix.trace y.val := by
    rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ standardBasis]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      standardBasis_repr, LinearMap.comp_apply, LieAlgebra.ad_apply]
    simp [Fin.sum_univ_succ, coordinateEquiv, standardBasis_apply, fromCoordinates,
      Ring.lie_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
    ring
  rw [hcalc, trace_eq_zero, mul_zero, zero_mul, sub_zero]

/-- The computed Killing form separates actual matrices. -/
theorem killingForm_separating (x : Algebra)
    (hx : ∀ y, killingForm ℂ Algebra x y = 0) : x = 0 := by
  have hoff (i j : Fin 4) (hij : i ≠ j) : x.val i j = 0 := by
    have he := hx (rootVector j i hij.symm)
    rw [killingForm_eq_trace] at he
    norm_num [rootVector, Matrix.trace_mul_single] at he
    exact he
  have h1 := hx (diagonal 1 (-1) 0)
  have h2 := hx (diagonal 0 1 (-1))
  have h3 := hx (diagonal 0 0 1)
  rw [killingForm_eq_trace] at h1 h2 h3
  norm_num [diagonal, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ] at h1 h2 h3
  have ht := trace_eq_zero x
  simp [Matrix.trace, Fin.sum_univ_succ] at ht
  apply Subtype.ext
  ext i j
  change x.val i j = 0
  by_cases hij : i = j
  · subst j
    fin_cases i
    · change x.val 0 0 = 0
      linear_combination (1/4:ℂ)*ht+(3/4:ℂ)*h1+(1/2:ℂ)*h2+(1/4:ℂ)*h3
    · change x.val 1 1 = 0
      linear_combination (1/4:ℂ)*ht-(1/4:ℂ)*h1+(1/2:ℂ)*h2+(1/4:ℂ)*h3
    · change x.val 2 2 = 0
      linear_combination (1/4:ℂ)*ht-(1/4:ℂ)*h1-(1/2:ℂ)*h2+(1/4:ℂ)*h3
    · change x.val 3 3 = 0
      linear_combination (1/4:ℂ)*ht-(1/4:ℂ)*h1-(1/2:ℂ)*h2-(3/4:ℂ)*h3
  · exact hoff i j hij

/-- Actual nondegeneracy of the Killing form, with no semisimplicity assumption. -/
instance algebra_isKilling : LieAlgebra.IsKilling ℂ Algebra where
  killingCompl_top_eq_bot := by
    apply le_antisymm
    · intro x hx
      change x = 0
      apply killingForm_separating x
      intro y
      have he := (LieModule.traceForm_isSymm ℂ Algebra Algebra).eq x y
      change killingForm ℂ Algebra x y = killingForm ℂ Algebra y x at he
      rw [he]
      exact ((LieIdeal.mem_killingCompl ℂ Algebra ⊤).mp hx) y (by trivial)
    · exact bot_le

/-- The actual matrix Lie algebra has trivial solvable radical. -/
instance algebra_hasTrivialRadical : LieAlgebra.HasTrivialRadical ℂ Algebra := inferInstance

/-- The actual diagonal Cartan action splits over the complex numbers. -/
instance cartan_isTriangularizable : LieModule.IsTriangularizable ℂ cartan Algebra := inferInstance

end BGG.Examples.Sl4


