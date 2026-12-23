import BGG.Examples.Sl2.Stage2
import BGG.Enveloping.Submodules
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Linarith

/-! Simplicity of the concrete rank-one Verma modules for all complex parameters. -/
noncomputable section
namespace BGG.Sl2.Verma
attribute [local instance 100] LieRing.ofAssociativeRing

lemma raise_coeff (μ : ℂ) (w : Space) (n : ℕ) :
    (raise μ w) n = ((n + 1 : ℂ) * (μ - n)) * w (n + 1) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, mul_add]
  | single j c =>
    rw [← Finsupp.smul_single_one j c]
    change (raise μ (c • v j)) n = _
    rw [map_smul]
    cases j with
    | zero => rw [raise_v_zero]; simp
    | succ j =>
      rw [raise_v_succ]
      by_cases hj : j = n
      · subst j; simp [v]; ring
      · simp [v, Ne.symm hj]

/-- Away from nonnegative integral parameters, the raising kernel is the top line. -/
lemma raise_ker_of_not_nat (μ : ℂ) (hμ : ∀ n : ℕ, μ ≠ (n : ℂ))
    {w : Space} (hw : raise μ w = 0) : w = w 0 • v 0 := by
  have hz (n : ℕ) : w (n + 1) = 0 := by
    have hc := congrArg (fun z : Space => z n) hw
    rw [raise_coeff] at hc
    have h1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero h1 (sub_ne_zero.mpr (hμ n)))
  ext n
  cases n with
  | zero => simp [v]
  | succ n => simp [v, hz n]

lemma generator_mem_of_not_nat (μ : ℂ) (hμ : ∀ n : ℕ, μ ≠ (n : ℂ))
    (N : Submodule U (Delta μ)) (hN : N ≠ ⊥) : generator μ ∈ N := by
  classical
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  obtain hex := quotient_raise_locally_nilpotent μ w
  let n := Nat.find hex
  have hn : (ι e)^n • w = 0 := Nat.find_spec hex
  have hn0 : n ≠ 0 := by intro h; apply hw0; simpa [h] using hn
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hr0 : (ι e)^r • w ≠ 0 := by
    apply Nat.find_min hex
    omega
  let q := (ι e)^r • w
  have hq : q ∈ N := N.smul_mem _ hw
  have he : ι e • q = 0 := by
    simpa only [q, hr, pow_succ', mul_smul] using hn
  have hk : raise μ (quotientEquiv μ q) = 0 := by
    simpa only [quotientEquiv_ι_smul, representation_e, map_zero] using
      congrArg (quotientEquiv μ) he
  have hc := raise_ker_of_not_nat μ hμ hk
  have hqeq : q = (quotientEquiv μ q) 0 • generator μ := by
    apply (quotientEquiv μ).injective
    simpa only [map_smul, quotientEquiv_generator] using hc
  have ha : (quotientEquiv μ q) 0 ≠ 0 := by
    intro ha
    apply hr0
    change q = 0
    rw [hqeq, ha, zero_smul]
  rw [hqeq] at hq
  exact ((N.restrictScalars ℂ).smul_mem_iff ha).mp hq

/-- The concrete relation quotient is simple for every parameter outside the natural numbers. -/
theorem delta_isSimple_of_not_nat (μ : ℂ) (hμ : ∀ n : ℕ, μ ≠ (n : ℂ)) :
    IsSimpleModule U (Delta μ) := by
  let : Nontrivial (Delta μ) := ⟨⟨generator μ, 0, generator_ne_zero μ⟩⟩
  apply (isSimpleModule_iff _ _).mpr
  constructor
  intro N
  by_cases hN : N = ⊥
  · exact Or.inl hN
  right
  have hg := generator_mem_of_not_nat μ hμ N hN
  apply top_unique
  rw [← RelationQuotient.generator_cyclic (relations μ), Submodule.span_le]
  intro q hq
  rcases hq with rfl
  exact hg

/-- At a nonnegative integral parameter the finite quotient has a nonzero proper kernel. -/
theorem delta_not_isSimple_nat (m : ℕ) : ¬ IsSimpleModule U (Delta (m : ℂ)) := by
  intro hs
  let := hs
  let N : Submodule U (Delta (m : ℂ)) :=
    BGG.lieSubmoduleToEnveloping (k := ℂ) (g := Algebra) (projectionHom m).ker
  have hN0 : N ≠ ⊥ := by
    intro hN
    have hmem : inclusion m (generator (-(m : ℂ) - 2)) ∈ N := by
      change inclusion m (generator (-(m : ℂ) - 2)) ∈ LinearMap.ker (projection m)
      rw [← range_inclusion_eq_ker_projection]
      exact ⟨_, rfl⟩
    rw [hN] at hmem
    have hi : inclusion m (generator (-(m : ℂ) - 2)) = inclusion m 0 := by
      simpa using hmem
    exact generator_ne_zero _ (inclusion_injective m hi)
  have hNt : N ≠ ⊤ := by
    intro hN
    have hm : generator (m : ℂ) ∈ N := by rw [hN]; trivial
    change projection m (generator (m : ℂ)) = 0 at hm
    have hc := congrFun hm (0 : Fin (m + 1))
    change (truncate m (quotientEquiv (m : ℂ) (generator (m : ℂ)))) 0 = 0 at hc
    rw [quotientEquiv_generator] at hc
    change (v 0) 0 = 0 at hc
    simp [v] at hc
  exact hNt ((eq_bot_or_eq_top N).resolve_left hN0)

/-- Humphreys 1.5: the actual sl2 Verma module is simple precisely off Z_{≥0}. -/
theorem delta_isSimple_iff (μ : ℂ) :
    IsSimpleModule U (Delta μ) ↔ ∀ n : ℕ, μ ≠ (n : ℂ) := by
  constructor
  · intro h n hn
    subst μ
    exact delta_not_isSimple_nat n h
  · exact delta_isSimple_of_not_nat μ

/-- The source of the integral-wall short exact sequence is a simple module. -/
theorem reflected_delta_isSimple (m : ℕ) :
    IsSimpleModule U (Delta (-(m : ℂ) - 2)) := by
  apply delta_isSimple_of_not_nat
  intro n hn
  have he : -(m : ℝ) - 2 = (n : ℝ) := by simpa using congrArg Complex.re hn
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end BGG.Sl2.Verma




