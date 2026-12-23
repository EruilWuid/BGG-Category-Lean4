import BGG.CategoryO.ExtFinite
import Mathlib.Tactic.LinearCombination

/-! The Euler sum of native Ext, and its additivity from the long exact sequence. -/
noncomputable section
namespace BGG.ExtEuler
open CategoryTheory CategoryTheory.Abelian Module
open scoped BigOperators
universe u v w

variable (K : Type u) [Field K] {C : Type v} [Category.{w} C]
  [Abelian C] [Linear K C] [HasExt C]

/-- The finite Euler sum through degree `d - 1`. -/
def eulerPrefix (X Y : C) (d : ℕ) : ℤ :=
  ∑ n ∈ Finset.range d, (-1 : ℤ)^n * (finrank K (Ext X Y n) : ℤ)

/-- Dimension of the image of the connecting map into degree `n`. -/
def boundaryRank (X : C) {S : ShortComplex C} (hS : S.ShortExact) : ℕ → ℕ
  | 0 => 0
  | n + 1 => finrank K ((hS.extClass.postcompOfLinear K X
      (rfl : n + 1 = n + 1)).range)

/-- At degree `n`, the dimension defect is the sum of the two adjacent connecting ranks. -/
theorem rank_defect (X : C) {S : ShortComplex C} (hS : S.ShortExact)
    (hFinite : ∀ Y : C, ∀ n : ℕ, Module.Finite K (Ext X Y n)) (n : ℕ) :
    (finrank K (Ext X S.X₁ n) : ℤ) - finrank K (Ext X S.X₂ n) +
      finrank K (Ext X S.X₃ n) =
      (boundaryRank K X hS n : ℤ) + boundaryRank K X hS (n + 1) := by
  let a := (Ext.mk₀ S.f).postcompOfLinear K X (add_zero n)
  let b := (Ext.mk₀ S.g).postcompOfLinear K X (add_zero n)
  let c := hS.extClass.postcompOfLinear K X (rfl : n + 1 = n + 1)
  have hab : Function.Exact a b :=
    (ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₂' X hS n)
  have hbc : Function.Exact b c :=
    (ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₃' X hS n (n+1) rfl)
  have ha : finrank K a.ker = boundaryRank K X hS n := by
    cases n with
    | zero =>
      letI := hS.mono_f
      have hi : Function.Injective a := Ext.postcomp_mk₀_injective_of_mono X S.f
      rw [LinearMap.ker_eq_bot.mpr hi, finrank_bot]
      rfl
    | succ n =>
      let p := hS.extClass.postcompOfLinear K X (rfl : n + 1 = n + 1)
      have hpa : Function.Exact p a := (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₁' X hS n (n+1) rfl)
      rw [hpa.linearMap_ker_eq]
      rfl
  letI := hFinite S.X₁ n
  letI := hFinite S.X₂ n
  letI := hFinite S.X₃ n
  have h₁ := a.finrank_range_add_finrank_ker
  have h₂ := b.finrank_range_add_finrank_ker
  have h₃ := c.finrank_range_add_finrank_ker
  rw [ha] at h₁
  rw [hab.linearMap_ker_eq] at h₂
  rw [hbc.linearMap_ker_eq] at h₃
  change boundaryRank K X hS (n + 1) + finrank K b.range = _ at h₃
  omega

/-- The dimension defects telescope, leaving only the final connecting image. -/
theorem prefix_defect (X : C) {S : ShortComplex C} (hS : S.ShortExact)
    (hFinite : ∀ Y : C, ∀ n : ℕ, Module.Finite K (Ext X Y n)) (d : ℕ) :
    eulerPrefix K X S.X₁ d - eulerPrefix K X S.X₂ d + eulerPrefix K X S.X₃ d =
      -((-1 : ℤ)^d * boundaryRank K X hS d) := by
  induction d with
  | zero => simp [eulerPrefix, boundaryRank]
  | succ d ih =>
    have h := rank_defect K X hS hFinite d
    simp only [eulerPrefix, Finset.sum_range_succ, pow_succ] at ⊢
    simp only [eulerPrefix] at ih
    linear_combination ih + (-1 : ℤ)^d * h

/-- The finite Euler sum is additive when the last connecting map has zero target. -/
theorem prefix_additive (X : C) {S : ShortComplex C} (hS : S.ShortExact)
    (hFinite : ∀ Y : C, ∀ n : ℕ, Module.Finite K (Ext X Y n))
    (d : ℕ) [Subsingleton (Ext X S.X₁ d)] :
    eulerPrefix K X S.X₂ d = eulerPrefix K X S.X₁ d + eulerPrefix K X S.X₃ d := by
  have h := prefix_defect K X hS hFinite d
  have hz : boundaryRank K X hS d = 0 := by
    cases d with
    | zero => rfl
    | succ d =>
      unfold boundaryRank
      apply Module.finrank_zero_of_subsingleton
  rw [hz, Nat.cast_zero, mul_zero, neg_zero] at h
  omega

end BGG.ExtEuler
