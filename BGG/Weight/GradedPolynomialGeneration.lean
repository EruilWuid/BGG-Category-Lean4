import BGG.Weight.GradedPolynomialEuler
import BGG.Weight.GradedPolynomialSelection

/-! Generation of the subalgebra by the selected homogeneous family.
The residue of the gradient is eliminated in the given degree. Euler's
formula then handles the remainder by strong induction. -/
set_option Elab.async false
noncomputable section
namespace BGG.GradedPolynomialExtension
open Module MvPolynomial
open scoped Classical
variable {K σ ι : Type*} [Field K] {A : Subalgebra K (MvPolynomial σ K)}
local notation "P" => MvPolynomial σ K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {E : Data A ι} {J : Type*} [Fintype J] (s : Selection E J)

variable [Fintype ι] [Fintype σ] [CharZero K]

theorem homogeneous_generated (T : Subalgebra K (P)) (ht : ∀ j, s.poly j ∈ T)
    (n : ℕ) (p : P) (ha : p ∈ A) (hp : p.IsHomogeneous n) : p ∈ T := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [scalar_of_degree_zero hp]
      exact T.algebraMap_mem _
    obtain ⟨c,hc,he⟩ := select_degree s (Nat.pos_of_ne_zero hn) ha hp
    let q := ∑ j, c j • s.poly j
    have hq : q.IsHomogeneous n := by
      apply (homogeneousSubmodule σ K n).sum_mem
      intro j _
      by_cases hj : c j = 0
      · rw [hj,zero_smul];exact Submodule.zero_mem _
      · apply Submodule.smul_mem
        rw [← hc j hj]
        exact s.homogeneous j
    have hqa : q ∈ A := A.sum_mem fun j _ => A.toSubmodule.smul_mem (c j) (s.mem j)
    have hqt : q ∈ T := T.sum_mem fun j _ => T.toSubmodule.smul_mem (c j) (ht j)
    have hz : gradient E (p-q) = 0 := by
      dsimp only [q]
      rw [map_sub,map_sum]
      simp only [map_smul,he,sub_self]
    have hh := gradient_kernel_mem E T (Nat.pos_of_ne_zero hn) ih (A.sub_mem ha hqa) (hp.sub hq) hz
    exact (sub_add_cancel p q) ▸ T.add_mem hh hqt

theorem generated (T : Subalgebra K (P)) (ht : ∀ j, s.poly j ∈ T) : A ≤ T := by
  intro p hp
  rw [← sum_homogeneousComponent p]
  exact T.sum_mem fun n _ => homogeneous_generated s T ht n _ (E.closed n p hp)
    (homogeneousComponent_isHomogeneous _ _)

def invariantEval : MvPolynomial J K →ₐ[K] A :=
  MvPolynomial.aeval (fun j => ⟨s.poly j,s.mem j⟩)

omit [Fintype ι] [Fintype σ] [CharZero K] in
theorem invariantEval_val (q : MvPolynomial J K) :
    (invariantEval s q).val = MvPolynomial.aeval s.poly q := by
  have he : A.val.comp (invariantEval s) = MvPolynomial.aeval s.poly := by
    ext j
    rw [AlgHom.comp_apply,invariantEval,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    rfl
  exact AlgHom.congr_fun he q

theorem invariantEval_surjective : Function.Surjective (invariantEval s) := by
  have hr : A ≤ (MvPolynomial.aeval s.poly).range :=
    generated s _ fun j => ⟨X j,MvPolynomial.aeval_X _ _⟩
  intro a
  obtain ⟨q,hq⟩ := hr a.property
  exact ⟨q,Subtype.ext ((invariantEval_val s q).trans hq)⟩

end BGG.GradedPolynomialExtension
