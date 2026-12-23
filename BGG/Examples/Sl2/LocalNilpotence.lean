import BGG.Examples.Sl2.Model
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section
namespace BGG.Sl2.Verma

lemma raise_pow_v_eq_zero (μ : ℂ) (n : ℕ) :
    (raise μ ^ (n + 1)) (v n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, raise_v_succ, map_smul, ih, smul_zero]

lemma raise_locally_nilpotent (μ : ℂ) (w : Space) :
    ∃ n : ℕ, (raise μ ^ n) w = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    refine ⟨max i j, ?_⟩
    rw [map_add, Module.End.pow_map_zero_of_le (le_max_left i j) hi,
      Module.End.pow_map_zero_of_le (le_max_right i j) hj, add_zero]
  | single n c =>
    refine ⟨n + 1, ?_⟩
    rw [← Finsupp.smul_single_one n c]
    change (raise μ ^ (n + 1)) (c • v n) = 0
    rw [map_smul, raise_pow_v_eq_zero, smul_zero]

end BGG.Sl2.Verma
