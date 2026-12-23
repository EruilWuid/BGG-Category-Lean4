import BGG.Center.TracePolynomialKilling
import BGG.Center.SymbolAdjoint

noncomputable section
namespace BGG.Center
open Module MvPolynomial BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L J : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [Fintype J] [DecidableEq J]

/-- The representation matrix with entries lifted into the enveloping algebra. -/
def quantumTraceMatrix (β : L ≃ₗ[K] Module.Dual K L)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) : Matrix J J (UniversalEnvelopingAlgebra K L) :=
  fun i j => UniversalEnvelopingAlgebra.ι K (traceMatrixVector β ρ i j)

def quantumTrace (β : L ≃ₗ[K] Module.Dual K L)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (d : ℕ) : UniversalEnvelopingAlgebra K L :=
  (quantumTraceMatrix β ρ ^ d).trace

 theorem matrix_commutator_pow {A : Type*} [Ring A]
    (S B M : Matrix J J A) (h : S*M-M*S=B*M-M*B) (d : ℕ) :
    S*M^d-M^d*S=B*M^d-M^d*B := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hh : S*(M^d*M)-(M^d*M)*S = (S*M^d-M^d*S)*M+M^d*(S*M-M*S) := by noncomm_ring
    rw [pow_succ, hh, ih, h]
    noncomm_ring

 theorem scalar_matrix_commutator {A : Type*} [Ring A] (a : A) (M : Matrix J J A) (i j : J) :
    (Matrix.scalar J a * M - M * Matrix.scalar J a) i j = ⁅a,M i j⁆ := by
  simp [Matrix.scalar, Matrix.mul_apply, Matrix.diagonal, Ring.lie_def]

 theorem quantumTraceMatrix_covariant (β : L ≃ₗ[K] Module.Dual K L)
    (hβ : ∀ x y z : L, β ⁅x,y⁆ z = -β y ⁅x,z⁆)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (x : L) :
    Matrix.scalar J (UniversalEnvelopingAlgebra.ι K x) * quantumTraceMatrix β ρ -
        quantumTraceMatrix β ρ * Matrix.scalar J (UniversalEnvelopingAlgebra.ι K x) =
      (-((ρ x).map (algebraMap K (UniversalEnvelopingAlgebra K L)))) * quantumTraceMatrix β ρ -
        quantumTraceMatrix β ρ * (-((ρ x).map (algebraMap K (UniversalEnvelopingAlgebra K L)))) := by
  apply Matrix.ext
  intro i j
  rw [scalar_matrix_commutator]
  change ⁅UniversalEnvelopingAlgebra.ι K x,UniversalEnvelopingAlgebra.ι K (traceMatrixVector β ρ i j)⁆ = _
  rw [← LieHom.map_lie, lie_traceMatrixVector β hβ ρ]
  simp only [map_sub, map_sum, map_smul, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.neg_apply, Matrix.map_apply, quantumTraceMatrix, Algebra.smul_def,
    neg_mul, mul_neg, sub_neg_eq_add]
  simp only [Algebra.commutes (R:=K)]
  abel

 theorem trace_scalar_matrix_commutator {A : Type*} [Ring A] [Algebra K A]
    (B : Matrix J J K) (M : Matrix J J A) :
    ((B.map (algebraMap K A))*M-M*(B.map (algebraMap K A))).trace = 0 := by
  rw [Matrix.trace_sub]
  apply sub_eq_zero.mpr
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact Algebra.commutes (B j i) (M i j)

 theorem quantumTrace_lie_eq_zero (β : L ≃ₗ[K] Module.Dual K L)
    (hβ : ∀ x y z : L, β ⁅x,y⁆ z = -β y ⁅x,z⁆)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (d : ℕ) (x : L) :
    ⁅UniversalEnvelopingAlgebra.ι K x,quantumTrace β ρ d⁆ = 0 := by
  have hp := matrix_commutator_pow _ _ _ (quantumTraceMatrix_covariant β hβ ρ x) d
  have ht := congrArg Matrix.trace hp
  have hl : (Matrix.scalar J (UniversalEnvelopingAlgebra.ι K x) * quantumTraceMatrix β ρ ^ d -
      quantumTraceMatrix β ρ ^ d * Matrix.scalar J (UniversalEnvelopingAlgebra.ι K x)).trace =
      ⁅UniversalEnvelopingAlgebra.ι K x,quantumTrace β ρ d⁆ := by
    simp only [Matrix.trace, Matrix.diag_apply, scalar_matrix_commutator, quantumTrace, lie_sum]
  rw [hl] at ht
  rw [ht]
  have he : -((ρ x).map (algebraMap K (UniversalEnvelopingAlgebra K L))) =
      (-ρ x).map (algebraMap K (UniversalEnvelopingAlgebra K L)) := by ext i j; simp
  rw [he]
  exact trace_scalar_matrix_commutator _ _

variable {n : ℕ}

theorem quantumTrace_mem_center (b : Basis (Fin n) K L)
    (β : L ≃ₗ[K] Module.Dual K L)
    (hβ : ∀ x y z : L, β ⁅x,y⁆ z = -β y ⁅x,z⁆)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (d : ℕ) :
    quantumTrace β ρ d ∈ Subalgebra.center K (UniversalEnvelopingAlgebra K L) := by
  have he : LinearMap.mulLeft K (quantumTrace β ρ d) =
      LinearMap.mulRight K (quantumTrace β ρ d) := by
    apply (orderedMonomialBasis b).ext
    intro w
    change quantumTrace β ρ d * orderedMonomialBasis b w =
      orderedMonomialBasis b w * quantumTrace β ρ d
    rw [orderedMonomialBasis_apply]
    apply Commute.list_prod_right
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    apply Commute.symm
    exact sub_eq_zero.mp (quantumTrace_lie_eq_zero β hβ ρ d (b i))
  apply Subalgebra.mem_center_iff.mpr
  intro u
  exact (LinearMap.congr_fun he u).symm

 theorem quantumTraceMatrix_power_symbol (b : Basis (Fin n) K L)
    (β : L ≃ₗ[K] Module.Dual K L) (ρ : L →ₗ⁅K⁆ Matrix J J K) (d : ℕ) :
    ∀ i j, (quantumTraceMatrix β ρ ^ d) i j ∈ wordFiltration b d ∧
      polynomialSymbol b d ((quantumTraceMatrix β ρ ^ d) i j) =
        (tracePolynomialMatrix b β ρ ^ d) i j := by
  induction d with
  | zero =>
    intro i j
    by_cases h : i=j
    · simp only [pow_zero, Matrix.one_apply, h, ite_true]
      refine ⟨one_mem_wordFiltration b 0, ?_⟩
      simp [polynomialSymbol_apply, homogeneousComponent_eq_self (isHomogeneous_one (Fin n) K)]
    · simp [pow_zero, Matrix.one_apply, h]
  | succ d ih =>
    intro i j
    simp only [pow_succ, Matrix.mul_apply]
    constructor
    · apply Submodule.sum_mem
      intro k hk
      exact mul_mem_wordFiltration b (ih i k).1 (iota_mem_wordFiltration b _)
    · rw [map_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hq : quantumTraceMatrix β ρ k j ∈ wordFiltration b 1 := iota_mem_wordFiltration b _
      rw [polynomialSymbol_mul b (ih i k).1 hq, (ih i k).2]
      congr 1
      exact polynomialSymbol_iota b _

 theorem quantumTrace_mem_wordFiltration (b : Basis (Fin n) K L)
    (β : L ≃ₗ[K] Module.Dual K L) (ρ : L →ₗ⁅K⁆ Matrix J J K) (d : ℕ) :
    quantumTrace β ρ d ∈ wordFiltration b d := by
  apply Submodule.sum_mem
  intro i hi
  exact (quantumTraceMatrix_power_symbol b β ρ d i i).1

 theorem quantumTrace_polynomialSymbol (b : Basis (Fin n) K L)
    (β : L ≃ₗ[K] Module.Dual K L) (ρ : L →ₗ⁅K⁆ Matrix J J K) (d : ℕ) :
    polynomialSymbol b d (quantumTrace β ρ d) = tracePolynomial b β ρ d := by
  change polynomialSymbol b d (∑ i, (quantumTraceMatrix β ρ ^ d) i i) =
    ∑ i, (tracePolynomialMatrix b β ρ ^ d) i i
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (quantumTraceMatrix_power_symbol b β ρ d i i).2

end BGG.Center




