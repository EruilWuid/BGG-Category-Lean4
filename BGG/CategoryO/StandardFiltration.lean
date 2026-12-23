import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! Actual finite standard filtrations, independent of a choice of standard objects. -/
noncomputable section
namespace BGG

variable {A : Type*} [Ring A] {Λ : Type*}
variable (Δ : Λ → Type*) [∀ wt, AddCommGroup (Δ wt)] [∀ wt, Module A (Δ wt)]
variable (M : Type*) [AddCommGroup M] [Module A M]

/-- A finite chain of actual submodules with identified successive quotients. -/
structure StandardFiltration where
  length : ℕ
  step : ℕ → Submodule A M
  monotone : Monotone step
  zero : step 0 = ⊥
  exhaustive : step length = ⊤
  label : Fin length → Λ
  factor : ∀ i : Fin length,
    ((step (i.val + 1)) ⧸ (step i.val).comap (step (i.val + 1)).subtype) ≃ₗ[A]
      Δ (label i)

namespace StandardFiltration
variable {Δ M}

/-- Multiplicity counts quotient factors, rather than coefficients of a formal character. -/
def multiplicity (F : StandardFiltration (A := A) Δ M) (wt : Λ) : ℕ :=
  Nat.card {i : Fin F.length // F.label i = wt}

theorem step_eq_top (F : StandardFiltration (A := A) Δ M) {n : ℕ} (h : F.length ≤ n) :
    F.step n = ⊤ := by
  apply top_unique
  rw [← F.exhaustive]
  exact F.monotone h

theorem step_le_successor (F : StandardFiltration (A := A) Δ M) (i : ℕ) :
    F.step i ≤ F.step (i + 1) := F.monotone (Nat.le_succ i)

/-- Every element really occurs in the chain. -/
theorem mem_final (F : StandardFiltration (A := A) Δ M) (m : M) : m ∈ F.step F.length := by
  rw [F.exhaustive]
  trivial

/-- The number of factors is the sum of their actual multiplicities. -/
theorem sum_multiplicity [Fintype Λ] (F : StandardFiltration (A := A) Δ M) :
    ∑ wt, F.multiplicity wt = F.length := by
  classical
  change (∑ wt, Nat.card {i : Fin F.length // F.label i = wt}) = F.length
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv F.label), Nat.card_fin]

end StandardFiltration
end BGG




