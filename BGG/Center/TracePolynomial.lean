import BGG.Center.TracePolynomialMatrix
import BGG.Center.SymbolDegree
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! Trace polynomials in symmetric-algebra coordinates, using an invariant duality. -/
noncomputable section
namespace BGG.Center
open Module MvPolynomial
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L I J : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [Fintype J] [DecidableEq J]

/-- A matrix entry of a finite-dimensional representation, viewed as a linear functional. -/
def traceEntryForm (ρ : L →ₗ⁅K⁆ Matrix J J K) (i j : J) : Module.Dual K L where
  toFun x := ρ x i j
  map_add' x y := by simp
  map_smul' r x := by simp

/-- The vector corresponding to a representation matrix entry under the invariant duality. -/
def traceMatrixVector (β : L ≃ₗ[K] Module.Dual K L)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (i j : J) : L := β.symm (traceEntryForm ρ i j)

/-- The universal representation matrix in symmetric-algebra coordinates. -/
def tracePolynomialMatrix (b : Basis I K L) (β : L ≃ₗ[K] Module.Dual K L)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) : Matrix J J (MvPolynomial I K) :=
  fun i j => generatorPolynomial b (traceMatrixVector β ρ i j)

/-- The degree-d trace polynomial transported from g* to g by the invariant form. -/
def tracePolynomial (b : Basis I K L) (β : L ≃ₗ[K] Module.Dual K L)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (d : ℕ) : MvPolynomial I K :=
  Matrix.trace (tracePolynomialMatrix b β ρ ^ d)

/-- Infinitesimal covariance of the representation matrix entries under invariant duality. -/
theorem lie_traceMatrixVector (β : L ≃ₗ[K] Module.Dual K L)
    (hβ : ∀ x y z : L, β ⁅x,y⁆ z = -β y ⁅x,z⁆)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (x : L) (i j : J) :
    ⁅x,traceMatrixVector β ρ i j⁆ =
      (∑ k, ρ x k j • traceMatrixVector β ρ i k) -
      (∑ k, ρ x i k • traceMatrixVector β ρ k j) := by
  apply β.injective
  ext y
  simp only [hβ, traceMatrixVector, LinearEquiv.apply_symm_apply, traceEntryForm,
    LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_sum, map_smul,
    LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hr := congrArg (fun A : Matrix J J K => A i j) (ρ.map_lie x y)
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply] at hr
  rw [hr, neg_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact mul_comm _ _

/-- The adjoint derivative of the universal matrix is a matrix commutator. -/
theorem adjoint_tracePolynomialMatrix (b : Basis I K L) (β : L ≃ₗ[K] Module.Dual K L)
    (hβ : ∀ x y z : L, β ⁅x,y⁆ z = -β y ⁅x,z⁆)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (x : L) :
    matrixDerivation (adjointPolynomial b x) (tracePolynomialMatrix b β ρ) =
      (-((ρ x).map MvPolynomial.C)) * tracePolynomialMatrix b β ρ -
        tracePolynomialMatrix b β ρ * (-((ρ x).map MvPolynomial.C)) := by
  apply Matrix.ext
  intro i j
  change adjointPolynomial b x (generatorPolynomial b (traceMatrixVector β ρ i j)) = _
  rw [adjointPolynomial_generator, lie_traceMatrixVector β hβ ρ]
  simp only [map_sub, map_sum, map_smul, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.neg_apply, Matrix.map_apply, tracePolynomialMatrix,
    ← MvPolynomial.C_mul', neg_mul, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  simp only [mul_comm (generatorPolynomial b _) (MvPolynomial.C _)]
  abel

/-- Trace polynomials of every finite-dimensional representation are actual adjoint invariants. -/
theorem tracePolynomial_invariant (b : Basis I K L) (β : L ≃ₗ[K] Module.Dual K L)
    (hβ : ∀ x y z : L, β ⁅x,y⁆ z = -β y ⁅x,z⁆)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (d : ℕ) (x : L) :
    adjointPolynomial b x (tracePolynomial b β ρ d) = 0 :=
  derivation_trace_pow_eq_zero (adjointPolynomial b x) _ _
    (adjoint_tracePolynomialMatrix b β hβ ρ x) d

/-- The trace polynomial has homogeneous degree d, including the zero polynomial case. -/
theorem tracePolynomial_homogeneous (b : Basis I K L) (β : L ≃ₗ[K] Module.Dual K L)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (d : ℕ) : IsHomogeneous (tracePolynomial b β ρ d) d := by
  have hm : ∀ d i j, IsHomogeneous ((tracePolynomialMatrix b β ρ ^ d) i j) d := by
    intro d
    induction d with
    | zero =>
      intro i j
      by_cases h : i=j
      · simp only [pow_zero, Matrix.one_apply, h, ite_true]
        exact isHomogeneous_one I K
      · simp only [pow_zero, Matrix.one_apply, h, ite_false]
        exact isHomogeneous_zero I K 0
    | succ d ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      apply IsHomogeneous.sum
      intro k hk
      exact (ih i k).mul (generatorPolynomial_homogeneous b _)
  change IsHomogeneous (∑ i, (tracePolynomialMatrix b β ρ ^ d) i i) d
  apply IsHomogeneous.sum
  intro i hi
  exact hm d i i

end BGG.Center




