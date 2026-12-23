import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic

/-! Finite rational parameter spaces can be faithfully realized in the reals.
This is a rational linear embedding, not a field embedding. -/
noncomputable section
namespace BGG.Weight
universe u

/-- Every finite rational vector space embeds linearly in the real numbers. -/
theorem exists_injective_real_linearMap (V : Type u) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] : ∃ f : V →ₗ[ℚ] ℝ, Function.Injective f := by
  apply Module.Free.exists_linearMap_injective_of_lift_rank_lt
  rw [← Module.finrank_eq_rank,Real.rank_rat_real,
    Cardinal.lift_natCast,Cardinal.lift_continuum]
  exact Cardinal.nat_lt_continuum _

/-- A nonzero distinguished parameter can be sent to one without losing injectivity. -/
theorem exists_normalized_real_linearMap (V : Type u) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (v₀ : V) (hv₀ : v₀ ≠ 0) :
    ∃ f : V →ₗ[ℚ] ℝ, Function.Injective f ∧ f v₀ = 1 := by
  obtain ⟨g,hg⟩ := exists_injective_real_linearMap V
  have hg₀ : g v₀ ≠ 0 := by
    intro h
    exact hv₀ (hg (h.trans g.map_zero.symm))
  let f : V →ₗ[ℚ] ℝ := (g v₀)⁻¹ • g
  refine ⟨f,?_,?_⟩
  · intro x y h
    apply hg
    change (g v₀)⁻¹ * g x = (g v₀)⁻¹ * g y at h
    exact mul_left_cancel₀ (inv_ne_zero hg₀) h
  · change (g v₀)⁻¹ * g v₀ = 1
    exact inv_mul_cancel₀ hg₀

/-- Under a normalized faithful realization, equality with any rational value is exact. -/
theorem normalized_real_eq_rat_iff {V : Type u} [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] ℝ) (hf : Function.Injective f) (v₀ : V) (h₀ : f v₀ = 1)
    (v : V) (q : ℚ) : f v = (q : ℝ) ↔ v = q • v₀ := by
  have hq : f (q • v₀) = (q : ℝ) := by rw [map_smul,h₀]; simp
  rw [← hq]
  exact hf.eq_iff

end BGG.Weight
