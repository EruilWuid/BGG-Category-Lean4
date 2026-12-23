import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Traces of powers are constant under matrix commutator derivations. -/
noncomputable section
namespace BGG.Center
variable {K A J : Type*} [CommRing K] [CommRing A] [Algebra K A]
  [Fintype J] [DecidableEq J]

/-- Apply a derivation entrywise to a matrix. -/
def matrixDerivation (D : Derivation K A A) (M : Matrix J J A) : Matrix J J A :=
  fun i j => D (M i j)

@[simp] theorem matrixDerivation_add (D : Derivation K A A) (M N : Matrix J J A) :
    matrixDerivation D (M+N) = matrixDerivation D M + matrixDerivation D N := by
  ext i j; exact map_add D _ _

@[simp] theorem matrixDerivation_one (D : Derivation K A A) :
    matrixDerivation D (1 : Matrix J J A) = 0 := by
  ext i j
  by_cases h : i=j <;> simp [matrixDerivation, Matrix.one_apply, h]

theorem matrixDerivation_mul (D : Derivation K A A) (M N : Matrix J J A) :
    matrixDerivation D (M*N) = matrixDerivation D M * N + M * matrixDerivation D N := by
  ext i j
  simp only [matrixDerivation, Matrix.mul_apply, Matrix.add_apply, map_sum, D.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  exact mul_comm _ _

/-- Entrywise derivation commutes with trace. -/
theorem derivation_trace (D : Derivation K A A) (M : Matrix J J A) :
    D (Matrix.trace M) = Matrix.trace (matrixDerivation D M) := by
  simp [Matrix.trace, matrixDerivation, map_sum]

/-- A commutator derivative of a matrix differentiates all its powers by the same commutator. -/
theorem matrixDerivation_pow_of_commutator (D : Derivation K A A)
    (B M : Matrix J J A) (h : matrixDerivation D M = B*M-M*B) (d : ℕ) :
    matrixDerivation D (M^d) = B*M^d-M^d*B := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, matrixDerivation_mul, ih, h]
    simp only [sub_mul, mul_sub, Matrix.mul_assoc]
    abel

/-- The trace of every power is annihilated by a commutator derivation. -/
theorem derivation_trace_pow_eq_zero (D : Derivation K A A) (B M : Matrix J J A)
    (h : matrixDerivation D M = B*M-M*B) (d : ℕ) :
    D (Matrix.trace (M^d)) = 0 := by
  rw [derivation_trace, matrixDerivation_pow_of_commutator D B M h,
    Matrix.trace_sub, Matrix.trace_mul_comm B (M^d), sub_self]
end BGG.Center

