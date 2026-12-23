import BGG.Examples.Sl2.RootBase
import BGG.Weight.IntegralPartAddition

/-! Testing §7.4(c) on the defining rank one root system. Two identical
weights with empty integral subsystem can have a nonzero integral sum. -/
set_option Elab.async false
noncomputable section
namespace BGG.Sl2
open LieAlgebra.IsKilling BGG.Weight BGG.Weight.RootCosetIntegralPart
local notation "H" => diagonalSubalgebra
local notation "R" => rootSystem H
local notation "δ" => diagonalWeight (1/2)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem half_weight_nonintegral (a : diagonalSubalgebra.root) : ¬ IntegralRoot H δ a := by
  rintro ⟨k,hk⟩
  have hn (z : ℤ) (he : (1/2:ℂ) = (z:ℂ)) : False := by
    have h : (2:ℂ) * (z:ℂ) = 1 := by rw [← he]; norm_num
    have hi : (2:ℤ) * z = 1 := by exact_mod_cast h
    omega
  rcases root_sign a with ha|ha
  · rw [(R).root.injective ha,coroot_alpha,diagonalWeight_h] at hk
    exact hn k hk
  · have hc := (R).coroot_eq_neg_iff.mpr ((R).root_eq_neg_iff.mp ha)
    rw [hc,coroot_alpha,map_neg,diagonalWeight_h] at hk
    exact hn (-k) (by rw [Int.cast_neg,← hk,neg_neg])

theorem half_weight_integralPart : integralPart H δ = 0 := by
  have he : project H δ δ = 0 := by
    apply eq_of_coroots H δ standardBase
    intro a
    exact (half_weight_nonintegral a.val a.property).elim
  exact congrArg Subtype.val he

theorem doubled_half_integral : IntegralRoot H (δ+δ) alpha := by
  refine ⟨1,?_⟩
  rw [coroot_alpha,LinearMap.add_apply,diagonalWeight_h]
  norm_num

theorem doubled_half_part_value : integralPart H (δ+δ) hInDiagonal = 1 := by
  have he := project_coroot H (δ+δ) (δ+δ) ⟨alpha,doubled_half_integral⟩
  change integralPart H (δ+δ) ((R).coroot alpha) = (δ+δ) ((R).coroot alpha) at he
  rw [coroot_alpha,LinearMap.add_apply,diagonalWeight_h] at he
  rw [he]; norm_num

theorem integral_part_additivity_counterexample :
    ∃ x y : diagonalSubalgebra →ₗ[ℂ] ℂ,
      (∀ a, IntegralRoot H x a ↔ IntegralRoot H y a) ∧
      (∃ a, IntegralRoot H (x+y) a ∧ ¬ IntegralRoot H x a) ∧
      integralPart H (x+y) ≠ integralPart H x + integralPart H y := by
  refine ⟨δ,δ,fun _ => Iff.rfl,⟨alpha,doubled_half_integral,half_weight_nonintegral alpha⟩,?_⟩
  intro he
  rw [half_weight_integralPart,add_zero] at he
  have h := doubled_half_part_value
  rw [he,LinearMap.zero_apply] at h
  exact zero_ne_one h

end BGG.Sl2
