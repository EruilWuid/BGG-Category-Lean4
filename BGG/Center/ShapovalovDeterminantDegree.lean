import BGG.Center.ShapovalovDegree
import BGG.Verma.OrbitSimplicity

/-! The actual Shapovalov determinant is a nonzero polynomial, with the degree
bound obtained from its finite PBW rows. The root-factor divisibility remains separate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A polynomial determinant has degree at most the sum of column degree bounds. -/
theorem polynomial_det_totalDegree_le {K σ ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ K)) (d : ι → ℕ)
    (hd : ∀ i j, (A i j).totalDegree ≤ d j) :
    A.det.totalDegree ≤ ∑ j, d j := by
  have hprod (p : Equiv.Perm ι) (s : Finset ι) :
      (∏ j ∈ s, A (p j) j).totalDegree ≤ ∑ j ∈ s, d j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hd _ _) ih)
  change A.det ∈ polynomialDegreeLE σ (∑ j, d j)
  rw [Matrix.det_apply]
  apply Submodule.sum_mem
  intro p hp
  have hmem : (∏ j, A (p j) j) ∈ polynomialDegreeLE σ (∑ j, d j) := by
    exact hprod p Finset.univ
  exact (polynomialDegreeLE (K:=K) σ (∑ j, d j)).toAddSubgroup.zsmul_mem hmem (p.sign : ℤ)

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Entrywise Cartan coordinates commute with the actual universal determinant. -/
theorem shapovalovDeterminant_polynomial (ν : H →ₗ[K] K) :
    cartanPolynomial H Δ (Verma.shapovalovDeterminant H Δ ν) =
      ((Verma.shapovalovMatrix H Δ ν).map (cartanPolynomial H Δ)).det := by
  letI := cartanEnvelopingCommRing H Δ
  exact AlgHom.map_det (cartanPolynomial H Δ) _

/-- The universal determinant is nonzero in the actual polynomial Cartan coordinates. -/
theorem shapovalovDeterminant_polynomial_ne_zero (ν : H →ₗ[K] K) :
    cartanPolynomial H Δ (Verma.shapovalovDeterminant H Δ ν) ≠ 0 := by
  intro hz
  apply Verma.shapovalovDeterminant_ne_zero H Δ ν
  apply (cartanPolynomialEquiv H Δ).injective
  exact hz.trans (map_zero (cartanPolynomial H Δ)).symm

/-- The polynomial determinant degree is at most the sum of lengths in its finite PBW fiber. -/
theorem shapovalovDeterminant_totalDegree (ν : H →ₗ[K] K) :
    (cartanPolynomial H Δ (Verma.shapovalovDeterminant H Δ ν)).totalDegree ≤
      ∑ w : Verma.WeightWords H Δ ν, w.val.val.length := by
  classical
  rw [shapovalovDeterminant_polynomial]
  apply polynomial_det_totalDegree_le
  intro i j
  exact (shapovalov_coefficient_totalDegree H Δ i.val.val j.val.val).trans (min_le_right _ _)

end BGG.Center
