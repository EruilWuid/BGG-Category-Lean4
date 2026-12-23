import BGG.CategoryO.StandardFiltration
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-! The length of an actual flag with one-dimensional factors is its dimension. -/
noncomputable section
namespace BGG.StandardFiltration
variable {K A M Λ : Type*} [Field K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
  [Module.Finite K M] {Δ : Λ → Type*}
  [∀ wt, AddCommGroup (Δ wt)] [∀ wt, Module K (Δ wt)]
  [∀ wt, Module A (Δ wt)] [∀ wt, IsScalarTower K A (Δ wt)]

/-- Each actual step has dimension equal to its number of one-dimensional factors. -/
theorem step_finrank_of_one_dimensional (F : BGG.StandardFiltration (A := A) Δ M)
    (hΔ : ∀ wt, Module.finrank K (Δ wt) = 1) {n : ℕ} (hn : n ≤ F.length) :
    Module.finrank K (F.step n) = n := by
  induction n with
  | zero => rw [F.zero]; exact Module.finrank_zero_of_subsingleton
  | succ n ih =>
    have ih' := ih (Nat.le_trans (Nat.le_succ n) hn)
    let i : Fin F.length := ⟨n, Nat.lt_of_succ_le hn⟩
    let P := F.step n
    let Q := F.step (n+1)
    let R := P.comap Q.subtype
    letI : Module.Finite K Q := Module.Finite.of_injective (Q.subtype.restrictScalars K) Q.subtype_injective
    have hfactor : Module.finrank K (Q ⧸ R) = 1 := by
      exact ((F.factor i).restrictScalars K).finrank_eq.trans (hΔ (F.label i))
    have hR : Module.finrank K R = n := by
      exact ((Submodule.comapSubtypeEquivOfLe (F.step_le_successor n)).restrictScalars K).finrank_eq.trans ih'
    have hsum := (R.restrictScalars K).finrank_quotient_add_finrank
    change Module.finrank K (Q ⧸ R) + Module.finrank K R = Module.finrank K Q at hsum
    rw [hfactor, hR] at hsum
    simpa only [Nat.add_comm] using hsum.symm

/-- An actual complete flag with one-dimensional factors has precisely dim(M) factors. -/
theorem length_eq_finrank_of_one_dimensional (F : BGG.StandardFiltration (A := A) Δ M)
    (hΔ : ∀ wt, Module.finrank K (Δ wt) = 1) :
    F.length = Module.finrank K M := by
  have h := F.step_finrank_of_one_dimensional hΔ (Nat.le_refl F.length)
  rw [F.exhaustive] at h
  exact h.symm.trans ((Submodule.topEquiv : (⊤ : Submodule A M) ≃ₗ[A] M).restrictScalars K).finrank_eq
end BGG.StandardFiltration