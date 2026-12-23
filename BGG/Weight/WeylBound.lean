import BGG.Weight.Order
import Mathlib.Data.Finsupp.Interval

/-! Finite root-order bounds from a finite family of linear transformations with zero average. -/
noncomputable section
namespace BGG
variable {K V I J : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [Fintype J]

/-- Nonnegative simple-root coefficients with a fixed total have finite possibilities.
Applied to Weyl translates, the zero-average identity supplies this fixed total.
This proof works over any characteristic-zero field; it uses no order on the field. -/
theorem finite_of_weightLE_zero_average {α : I → V} (hα : LinearIndependent K α)
    (T : J → V →ₗ[K] V) (j₀ : J) (h₀ : T j₀ = LinearMap.id)
    (hT : ∀ v, ∑ j, T j v = 0) (μ : V) :
    {v : V | ∀ j, WeightLE (k := K) α (T j v) μ}.Finite := by
  classical
  let S : Set V := {v | ∀ j, WeightLE (k := K) α (T j v) μ}
  by_cases hs : S.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hs
    choose c₀ hc₀ using hv₀
    let C : I →₀ ℕ := ∑ j, c₀ j
    have hC : positiveCombination (k := K) α C = Fintype.card J • μ := by
      dsimp [C]
      rw [map_sum]
      simp_rw [← hc₀]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hT, sub_zero]
    have hsubset : S ⊆ (fun c : I →₀ ℕ => μ - positiveCombination (k := K) α c) '' Set.Icc 0 C := by
      intro v hv
      choose c hc using hv
      have hsum : ∑ j, c j = C := by
        apply positiveCombination_injective hα
        rw [map_sum, hC]
        simp_rw [← hc]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hT, sub_zero]
      have hle : c j₀ ≤ C := by
        rw [← hsum]
        exact Finset.single_le_sum (fun j hj => bot_le) (Finset.mem_univ j₀)
      refine ⟨c j₀, ⟨bot_le, hle⟩, ?_⟩
      have he := hc j₀
      rw [h₀, LinearMap.id_apply] at he
      change μ - positiveCombination (k := K) α (c j₀) = v
      rw [← he]
      abel
    exact ((Set.finite_Icc 0 C).image _).subset hsubset
  · have : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
    change S.Finite
    rw [this]
    exact Set.finite_empty

end BGG

