import BGG.Examples.Sl2.GeneralHighestWeight
import BGG.Examples.Sl2.Stage2
import BGG.Lie.LocalFinite
import BGG.CategoryO.Basic

noncomputable section
namespace BGG.Sl2.Verma
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The old monomial weights are ordinary weights for the full diagonal subalgebra. -/
theorem monomial_mem_weightSpace (μ : ℂ) (n : ℕ) :
    monomial μ n ∈ LieModule.weightSpace (Delta μ) (diagonalWeight (μ - 2 * (n : ℂ))) := by
  rw [LieModule.mem_weightSpace]
  intro x
  change ι (x : Algebra) • monomial μ n = diagonalWeight (μ - 2 * (n : ℂ)) x • monomial μ n
  rw [diagonal_eq_smul x, map_smul, smul_assoc, h_monomial]
  change _ = ((μ - 2 * (n : ℂ)) * x.val.val 0 0) • monomial μ n
  rw [smul_smul, mul_comm]

theorem delta_weightSemisimple (μ : ℂ) : BGG.WeightSemisimple ℂ diagonalSubalgebra (Delta μ) := by
  let S : LieSubmodule ℂ diagonalSubalgebra (Delta μ) :=
    ⨆ χ : diagonalSubalgebra →ₗ[ℂ] ℂ, LieModule.weightSpace (Delta μ) χ
  change S = ⊤
  apply top_unique
  intro q _
  have hq : q ∈ Submodule.span ℂ (Set.range (monomial μ)) := by
    rw [monomials_span]
    trivial
  have hspan : Submodule.span ℂ (Set.range (monomial μ)) ≤
      S.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro w ⟨n, rfl⟩
    exact (le_iSup (fun χ : diagonalSubalgebra →ₗ[ℂ] ℂ =>
      LieModule.weightSpace (Delta μ) χ) (diagonalWeight (μ - 2 * (n : ℂ))))
        (monomial_mem_weightSpace μ n)
  exact hspan hq

lemma toEnd_e_pow (μ : ℂ) (n : ℕ) (q : Delta μ) :
    (LieModule.toEnd ℂ Algebra (Delta μ) e ^ n) q = (ι e)^n • q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    change ι e • ((ι e)^n • q) = (ι e)^(n+1) • q
    rw [pow_succ', mul_smul]

theorem delta_locallyFinite (μ : ℂ) : BGG.LocallyFinite ℂ positiveSubalgebra (Delta μ) := by
  apply BGG.locallyFinite_lieLine_of_locallyNilpotent e
  intro q
  obtain ⟨n, hn⟩ := quotient_raise_locally_nilpotent μ q
  exact ⟨n, by rw [toEnd_e_pow, hn]⟩

/-- Regression theorem for all complex highest weights: the verified infinite-dimensional
Verma quotient satisfies all three new category O conditions for the standard sl2 data. -/
theorem delta_isInCategoryO (μ : ℂ) :
    BGG.IsInCategoryO ℂ Algebra diagonalSubalgebra positiveSubalgebra (Delta μ) :=
  ⟨inferInstance, delta_weightSemisimple μ, delta_locallyFinite μ⟩

end BGG.Sl2.Verma

