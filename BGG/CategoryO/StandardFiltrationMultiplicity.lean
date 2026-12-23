import BGG.CategoryO.StandardFiltration
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite multiplicity vectors for actual standard filtrations, including infinite label sets. -/
noncomputable section
namespace BGG.StandardFiltration
variable {A Λ : Type*} [Ring A]
  {S : Λ → Type*} [∀ wt, AddCommGroup (S wt)] [∀ wt, Module A (S wt)]
  {M : Type*} [AddCommGroup M] [Module A M]

/-- A finite-support integer vector counting actual quotient factors. -/
def multiplicityVector (F : BGG.StandardFiltration (A:=A) S M) : Λ →₀ ℤ :=
  ∑ i : Fin F.length, Finsupp.single (F.label i) 1

/-- The integer coefficient is the actual number of factors with the given label. -/
theorem multiplicityVector_apply (F : BGG.StandardFiltration (A:=A) S M) (wt : Λ) :
    F.multiplicityVector wt = (F.multiplicity wt : ℤ) := by
  classical
  simp only [multiplicityVector, Finsupp.finsetSum_apply, Finsupp.single_apply]
  simp only [multiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_boole]

/-- Labels with nonzero multiplicity form a finite set even when the label type is infinite. -/
theorem finite_nonzero_multiplicity (F : BGG.StandardFiltration (A:=A) S M) :
    Set.Finite {wt | F.multiplicity wt ≠ 0} := by
  have he : {wt | F.multiplicity wt ≠ 0} = (F.multiplicityVector.support : Set Λ) := by
    ext wt
    simp [F.multiplicityVector_apply, Finsupp.mem_support_iff]
  rw [he]
  exact Finset.finite_toSet _
/-- Summing the finite multiplicity vector recovers the actual flag length. -/
theorem multiplicityVector_total (F : BGG.StandardFiltration (A:=A) S M) :
    Finsupp.linearCombination ℤ (fun _ : Λ => (1 : ℤ)) F.multiplicityVector = (F.length : ℤ) := by
  classical
  simp [multiplicityVector, map_sum, Finsupp.linearCombination_single]
end BGG.StandardFiltration

