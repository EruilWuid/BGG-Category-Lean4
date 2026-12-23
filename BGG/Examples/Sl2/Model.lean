import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Module

noncomputable section

namespace BGG.Sl2.Verma

abbrev Space := ℕ →₀ ℂ

def v (n : ℕ) : Space := Finsupp.single n 1

def lower : Module.End ℂ Space :=
  Finsupp.linearCombination ℂ (fun n => v (n + 1))

def cartan (μ : ℂ) : Module.End ℂ Space :=
  Finsupp.linearCombination ℂ (fun n => (μ - 2 * (n : ℂ)) • v n)

def raise (μ : ℂ) : Module.End ℂ Space :=
  Finsupp.linearCombination ℂ (fun n => ((n : ℂ) * (μ - n + 1)) • v (n - 1))

@[simp] lemma lower_v (n : ℕ) : lower (v n) = v (n + 1) := by
  simp [lower, v]

@[simp] lemma cartan_v (μ : ℂ) (n : ℕ) :
    cartan μ (v n) = (μ - 2 * (n : ℂ)) • v n := by
  simp [cartan, v]

@[simp] lemma raise_v (μ : ℂ) (n : ℕ) :
    raise μ (v n) = ((n : ℂ) * (μ - n + 1)) • v (n - 1) := by
  simp [raise, v]

@[simp] lemma raise_v_zero (μ : ℂ) : raise μ (v 0) = 0 := by simp

@[simp] lemma raise_v_succ (μ : ℂ) (n : ℕ) :
    raise μ (v (n + 1)) = ((n + 1 : ℂ) * (μ - n)) • v n := by
  rw [raise_v]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  congr 1; ring

lemma ext_basis {a b : Module.End ℂ Space} (h : ∀ n, a (v n) = b (v n)) : a = b := by
  apply Finsupp.basisSingleOne.ext
  exact h

lemma cartan_lower (μ : ℂ) :
    cartan μ * lower - lower * cartan μ = (-2 : ℂ) • lower := by
  apply ext_basis
  intro n
  simp only [LinearMap.sub_apply, Module.End.mul_apply, lower_v, cartan_v,
    map_smul, LinearMap.smul_apply, Nat.cast_add, Nat.cast_one]
  module

lemma cartan_raise (μ : ℂ) :
    cartan μ * raise μ - raise μ * cartan μ = (2 : ℂ) • raise μ := by
  apply ext_basis
  intro n
  cases n with
  | zero => simp [Module.End.mul_apply]
  | succ n =>
    simp only [LinearMap.sub_apply, Module.End.mul_apply, raise_v_succ, cartan_v,
      map_smul, LinearMap.smul_apply, Nat.cast_add, Nat.cast_one]
    module

lemma raise_lower (μ : ℂ) :
    raise μ * lower - lower * raise μ = cartan μ := by
  apply ext_basis
  intro n
  cases n with
  | zero => simp [Module.End.mul_apply]
  | succ n =>
    simp only [LinearMap.sub_apply, Module.End.mul_apply, lower_v, raise_v_succ, cartan_v,
      map_smul, LinearMap.smul_apply, Nat.cast_add, Nat.cast_one]
    module

lemma v_ne_zero (n : ℕ) : v n ≠ 0 := by simp [v]

lemma lower_pow_v_zero (n : ℕ) : (lower ^ n) (v 0) = v n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, lower_v]

end BGG.Sl2.Verma



