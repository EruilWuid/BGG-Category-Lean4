import BGG.Weight.GradedPolynomialHilbert
import BGG.Weight.WeightedDegreeProduct

/-! Number and product of degrees of polynomial generators. When the
linear invariants vanish and a quadratic invariant exists the smallest
degree is two. -/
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

theorem degree_formula :
    Fintype.card σ = Fintype.card J ∧
    (∏ j, s.degree j) = Fintype.card ι ∧
    (∑ i, (Polynomial.X : Polynomial ℤ)^E.degree i) =
      WeightedMonomials.geometricProduct s.degree := by
  let : Nonempty ι := ⟨E.first⟩
  exact WeightedMonomials.arity_and_product s.degree E.degree s.positive _
    (numerator_polynomial s)

omit [Fintype ι] [Fintype σ] [CharZero K] in
theorem selected_nonzero (j : J) : s.poly j ≠ 0 := by
  intro h
  have hn := s.independent.ne_zero j
  exact hn ((congrArg (gradient E) h).trans (map_zero _))

omit [Fintype ι] [Fintype σ] [CharZero K] in
theorem degree_ge_two (hl : ∀ p : P, p ∈ A → p.IsHomogeneous 1 → p = 0) (j : J) :
    2 ≤ s.degree j := by
  have hd := s.positive j
  have hn : s.degree j ≠ 1 := fun h => selected_nonzero s j
    (hl _ (s.mem j) (h ▸ s.homogeneous j))
  omega

theorem degree_two (hl : ∀ p : P, p ∈ A → p.IsHomogeneous 1 → p = 0)
    (q : P) (ha : q ∈ A) (hq : q.IsHomogeneous 2) (hne : q ≠ 0) :
    ∃ j, s.degree j = 2 := by
  by_contra! hn
  obtain ⟨c,hc,he⟩ := select_degree s (by decide : 0 < 2) ha hq
  have hz : gradient E q = 0 := by
    rw [← he]
    exact Finset.sum_eq_zero fun j _ => by rw [not_not.mp (mt (hc j) (hn j)),zero_smul]
  have lower (m : ℕ) (hm : m < 2) (p : P) (hp : p ∈ A) (hh : p.IsHomogeneous m) :
      p ∈ (⊥ : Subalgebra K (P)) := by
    interval_cases m
    · rw [scalar_of_degree_zero hh]
      exact Subalgebra.algebraMap_mem _ _
    · rw [hl p hp hh]
      exact Subalgebra.zero_mem _
  have hcst := gradient_kernel_mem E ⊥ (by decide : 0 < 2) lower ha hq hz
  obtain ⟨a,ha'⟩ := Algebra.mem_bot.mp hcst
  have h0 : q.IsHomogeneous 0 := by rw [← ha'];exact isHomogeneous_C _ _
  have h := (h0.totalDegree hne).symm.trans (hq.totalDegree hne)
  omega

end BGG.GradedPolynomialExtension
