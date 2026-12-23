import BGG.Center.QuantumTrace
import BGG.Center.SymbolReindex

noncomputable section
namespace BGG.Center
open Module MvPolynomial BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L I I' J : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [Fintype J] [DecidableEq J]

 theorem tracePolynomial_rename (b : Basis I K L) (e : I ≃ I')
    (β : L ≃ₗ[K] Module.Dual K L) (ρ : L →ₗ⁅K⁆ Matrix J J K) (d : ℕ) :
    renameEquiv K e (tracePolynomial b β ρ d) = tracePolynomial (b.reindex e) β ρ d := by
  have hm : (tracePolynomialMatrix b β ρ).map (renameEquiv K e) =
      tracePolynomialMatrix (b.reindex e) β ρ := by
    apply Matrix.ext
    intro i j
    exact generatorPolynomial_rename b e _
  change renameEquiv K e (Matrix.trace (tracePolynomialMatrix b β ρ ^ d)) = _
  rw [AddMonoidHom.map_trace]
  have hp := Matrix.map_pow (tracePolynomialMatrix b β ρ) (renameEquiv K e).toRingHom d
  change (tracePolynomialMatrix b β ρ ^ d).map (renameEquiv K e) = _ at hp
  rw [hp]
  change ((tracePolynomialMatrix b β ρ).map (renameEquiv K e) ^ d).trace = _
  rw [hm]
  rfl

variable [CharZero K] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  {n : ℕ}

/-- Explicit central lifts of all finite-dimensional trace invariants. -/
def centralTrace (b : Basis (Fin n) K L) (ρ : L →ₗ⁅K⁆ Matrix J J K) (d : ℕ) :
    Subalgebra.center K (UniversalEnvelopingAlgebra K L) :=
  ⟨quantumTrace killingDual ρ d, quantumTrace_mem_center b killingDual killingDual_invariant ρ d⟩

 theorem centralTrace_mem_wordFiltration (b : Basis (Fin n) K L)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (d : ℕ) :
    (centralTrace b ρ d).val ∈ wordFiltration b d :=
  quantumTrace_mem_wordFiltration b killingDual ρ d

 theorem centralTrace_polynomialSymbol (b : Basis (Fin n) K L)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (d : ℕ) :
    polynomialSymbol b d (centralTrace b ρ d).val = killingTracePolynomial b ρ d :=
  quantumTrace_polynomialSymbol b killingDual ρ d

end BGG.Center
