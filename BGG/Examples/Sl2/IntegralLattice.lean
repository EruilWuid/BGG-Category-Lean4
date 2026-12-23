import BGG.Examples.Sl2.IntegralKernel
import Mathlib.LinearAlgebra.Projection

/-! The complete submodule lattice in the integral rank-one case. -/
noncomputable section
namespace BGG.Sl2.Verma
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A proper submodule cannot supplement the reflected kernel. -/
theorem proper_le_integralKernel (m : ℕ) (N : Submodule U (Delta (m : ℂ))) (hn : N ≠ ⊤) :
    N ≤ integralKernel m := by
  let S := integralKernel m
  have hc : IsCoatom S := integralKernel_isCoatom m
  have ha : IsAtom S := integralKernel_isAtom m
  by_contra h
  have hs : S ⊔ N = ⊤ := hc.2 _ (lt_of_le_not_ge le_sup_left (fun ht => h (le_sup_right.trans ht)))
  have hi : S ⊓ N = ⊥ := by
    by_contra hne
    have he : S ⊓ N = S := (ha.le_iff_eq hne).mp inf_le_left
    have hle : S ≤ N := he ▸ (inf_le_right : S ⊓ N ≤ N)
    exact hn ((sup_eq_right.mpr hle).symm.trans hs)
  have hcomp : IsCompl S N := ⟨disjoint_iff.mpr hi,codisjoint_iff.mpr hs⟩
  let p := S.projectionOnto N hcomp
  let q := (reflectedKernelEquiv m).symm.toLinearMap.comp p
  have hz : q (generator (m : ℂ)) = 0 := by
    apply quotient_no_other_weights _ (m : ℂ)
    · intro n he
      have hr := congrArg Complex.re he
      norm_num [Complex.mul_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) n]
    · rw [← q.map_smul,h_generator]
      exact (q.restrictScalars ℂ).map_smul _ _
  have hp : p (generator (m : ℂ)) = 0 :=
    (reflectedKernelEquiv m).symm.injective (hz.trans (map_zero _).symm)
  have hg : generator (m : ℂ) ∈ N :=
    (Submodule.projectionOnto_apply_eq_zero_iff hcomp).mp hp
  apply hn
  apply top_unique
  rw [← RelationQuotient.generator_cyclic (relations (m : ℂ)),Submodule.span_le]
  rintro _ rfl
  exact hg

/-- The only submodules are zero, the reflected simple kernel and the whole Verma module. -/
theorem integral_submodule_trichotomy (m : ℕ) (N : Submodule U (Delta (m : ℂ))) :
    N = ⊥ ∨ N = integralKernel m ∨ N = ⊤ := by
  by_cases ht : N = ⊤
  · exact Or.inr (Or.inr ht)
  by_cases hb : N = ⊥
  · exact Or.inl hb
  exact Or.inr (Or.inl (((integralKernel_isAtom m).le_iff_eq hb).mp
    (proper_le_integralKernel m N ht)))

end BGG.Sl2.Verma