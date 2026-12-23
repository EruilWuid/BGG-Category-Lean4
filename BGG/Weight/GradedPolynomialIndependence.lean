import BGG.Weight.GradedPolynomialSelection

/-! Linear independence of the selected differentials over the subalgebra.
The coordinates in the largest active generator degree are constants,
so every polynomial coefficient gives a scalar dependence of gradients. -/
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

variable [Fintype ι] (a : J → A)
  (ha : ∀ k : σ, (∑ j, (a j).val * pderiv k (s.poly j)) = 0)
include ha

theorem gradient_top_relation (n : ℕ) (hn : ∀ j, a j ≠ 0 → s.degree j ≤ n)
    (k : σ) (i : ι) :
    (∑ j, C (gradient E (s.poly j) (k,i)) *
      (if s.degree j = n then (a j).val else 0)) = 0 := by
  by_cases hi : E.degree i + 1 = n
  · have he := congrArg (coefficient E i) (ha k)
    rw [map_sum,map_zero] at he
    refine Eq.trans ?_ he
    apply Finset.sum_congr rfl
    intro j _
    rw [coefficient_factor]
    by_cases hz : a j = 0
    · simp [hz]
    have hj := hn j hz
    rw [coefficient_matching E (s.homogeneous j) k i (by omega)]
    by_cases h : s.degree j = n
    · rw [ite_eq_left h,mul_comm]
    · rw [gradient_support E (s.homogeneous j) (s.positive j) k i (by omega),map_zero,
        mul_zero,zero_mul]
  · apply Finset.sum_eq_zero
    intro j _
    split_ifs with h
    · rw [gradient_support E (s.homogeneous j) (s.positive j) k i (by omega),map_zero,zero_mul]
    · rw [mul_zero]

theorem gradient_top_zero (n : ℕ) (hn : ∀ j, a j ≠ 0 → s.degree j ≤ n)
    (j : J) (hj : s.degree j = n) : a j = 0 := by
  apply Subtype.ext
  change (a j).val = (0:P)
  ext d
  let b := fun t => if s.degree t = n then (a t).val.coeff d else 0
  have hb : ∑ t, b t • gradient E (s.poly t) = 0 := by
    ext x
    obtain ⟨k,i⟩ := x
    have he := congrArg (fun r : P => r.coeff d) (gradient_top_relation s a ha n hn k i)
    simp only [coeff_sum,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at he
    rw [Finset.sum_apply,Pi.zero_apply]
    refine Eq.trans ?_ he
    apply Finset.sum_congr rfl
    intro t _
    rw [coeff_C_mul,Pi.smul_apply,smul_eq_mul,mul_comm]
    dsimp only [b]
    split_ifs <;> simp
  have h := Fintype.linearIndependent_iff.mp s.independent b hb j
  rw [show b j = (a j).val.coeff d from ite_eq_left hj] at h
  exact h

theorem differentials_independent (j : J) : a j = 0 := by
  by_contra hj
  let u := Finset.univ.filter fun t => a t ≠ 0
  have hu : u.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image u s.degree hu
  exact (Finset.mem_filter.mp hi).2 (gradient_top_zero s a ha (s.degree i)
    (fun k hk => hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)) i rfl)

end BGG.GradedPolynomialExtension
