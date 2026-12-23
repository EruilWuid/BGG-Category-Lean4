import BGG.Examples.Sl2.Model
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace BGG.Sl2.Verma

lemma cartan_coeff (μ : ℂ) (w : Space) (n : ℕ) :
    (cartan μ w) n = (μ - 2 * (n : ℂ)) * w n := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, mul_add]
  | single j c =>
    rw [← Finsupp.smul_single_one j c]
    change (cartan μ (c • v j)) n = _
    rw [map_smul, cartan_v]
    by_cases hj : j = n
    · subst j; simp [v]; ring
    · simp [v, Ne.symm hj]

lemma weight_injective (μ : ℂ) : Function.Injective (fun n : ℕ => μ - 2 * (n : ℂ)) := by
  intro a b hab
  have : (a : ℂ) = (b : ℂ) := by linear_combination (-1 / 2 : ℂ) * hab
  exact_mod_cast this

lemma eigenspace_eq_span (μ : ℂ) (n : ℕ) :
    (cartan μ).eigenspace (μ - 2 * (n : ℂ)) = Submodule.span ℂ {v n} := by
  apply le_antisymm
  · intro w hw
    have heq := Module.End.mem_eigenspace_iff.mp hw
    have hc (j : ℕ) : (μ - 2 * (j : ℂ)) * w j = (μ - 2 * (n : ℂ)) * w j := by
      simpa only [cartan_coeff, Finsupp.smul_apply, smul_eq_mul] using congrArg (fun z : Space => z j) heq
    have hwj (j : ℕ) (hj : j ≠ n) : w j = 0 := by
      exact (mul_eq_mul_right_iff.mp (hc j)).resolve_left (fun h => hj (weight_injective μ h))
    have hrepr : w = w n • v n := by
      ext j
      by_cases hj : j = n
      · subst j; simp [v]
      · simp [v, hwj j hj, hj]
    rw [hrepr]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    intro w hw
    rcases Set.mem_singleton_iff.mp hw with rfl
    exact Module.End.mem_eigenspace_iff.mpr (cartan_v μ n)

lemma finrank_eigenspace (μ : ℂ) (n : ℕ) :
    Module.finrank ℂ ((cartan μ).eigenspace (μ - 2 * (n : ℂ))) = 1 := by
  rw [eigenspace_eq_span]
  exact finrank_span_singleton (v_ne_zero n)

lemma span_basis : Submodule.span ℂ (Set.range v) = ⊤ :=
  Finsupp.basisSingleOne.span_eq

lemma iSup_eigenspace (μ : ℂ) :
    (⨆ n : ℕ, (cartan μ).eigenspace (μ - 2 * (n : ℂ))) = ⊤ := by
  apply top_unique
  rw [← span_basis, Submodule.span_le]
  rintro w ⟨n, rfl⟩
  exact (le_iSup (fun n : ℕ => (cartan μ).eigenspace (μ - 2 * (n : ℂ))) n)
    (Module.End.mem_eigenspace_iff.mpr (cartan_v μ n))

lemma eigenspaces_independent (μ : ℂ) :
    iSupIndep (fun n : ℕ => (cartan μ).eigenspace (μ - 2 * (n : ℂ))) :=
  (cartan μ).eigenspaces_iSupIndep.comp (weight_injective μ)

lemma eigenspace_eq_bot (μ a : ℂ) (ha : ∀ n : ℕ, a ≠ μ - 2 * (n : ℂ)) :
    (cartan μ).eigenspace a = ⊥ := by
  apply bot_unique
  intro w hw
  change w = 0
  ext n
  have heq := congrArg (fun z : Space => z n) (Module.End.mem_eigenspace_iff.mp hw)
  simp only [cartan_coeff, Finsupp.smul_apply, smul_eq_mul] at heq
  exact (mul_eq_mul_right_iff.mp heq).resolve_left (Ne.symm (ha n))

end BGG.Sl2.Verma




