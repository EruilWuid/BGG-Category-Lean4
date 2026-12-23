import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel

/-!
# The order defined by nonnegative integral combinations of simple roots

This order is on the full ambient weight space, not only on weights occurring in a
particular module. A mathlib root-pairing base supplies the required independence.
-/
noncomputable section
namespace BGG
variable {k V I : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

/-- A finite nonnegative integral combination of chosen simple roots. -/
def positiveCombination (α : I → V) : (I →₀ ℕ) →+ V :=
  (Finsupp.linearCombination k α).toAddMonoidHom.comp
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom k))

@[simp] theorem positiveCombination_single (α : I → V) (i : I) (n : ℕ) :
    positiveCombination (k := k) α (Finsupp.single i n) = (n : k) • α i := by
  simp [positiveCombination]

theorem positiveCombination_injective {α : I → V} (hα : LinearIndependent k α) :
    Function.Injective (positiveCombination (k := k) α) := by
  intro c d hcd
  have hh := hα.finsuppLinearCombination_injective hcd
  ext i
  exact Nat.cast_injective (congrArg (fun f : I →₀ k => f i) hh)

/-- μ ≤ ν means that ν-μ is a nonnegative integral combination of simple roots. -/
def WeightLE (α : I → V) (μ ν : V) : Prop :=
  ∃ c : I →₀ ℕ, ν - μ = positiveCombination (k := k) α c

theorem weightLE_refl (α : I → V) (μ : V) : WeightLE (k := k) α μ μ :=
  ⟨0, by simp⟩

theorem weightLE_trans {α : I → V} {μ ν κ : V}
    (h₁ : WeightLE (k := k) α μ ν) (h₂ : WeightLE (k := k) α ν κ) :
    WeightLE (k := k) α μ κ := by
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  refine ⟨c + d, ?_⟩
  rw [map_add, ← hc, ← hd]
  abel

theorem weightLE_antisymm {α : I → V} (hα : LinearIndependent k α) {μ ν : V}
    (h₁ : WeightLE (k := k) α μ ν) (h₂ : WeightLE (k := k) α ν μ) : μ = ν := by
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  have hsum : c + d = 0 := by
    apply positiveCombination_injective hα
    rw [map_add, ← hc, ← hd, map_zero]
    abel
  have hc0 : c = 0 := by
    ext i
    have hi := congrArg (fun f : I →₀ ℕ => f i) hsum
    change c i + d i = 0 at hi
    exact (Nat.add_eq_zero_iff.mp hi).1
  rw [hc0, map_zero, sub_eq_zero] at hc
  exact hc.symm

/-- Kept explicit, since a weight space may be equipped with several choices of positive roots. -/
@[instance_reducible] def weightOrder (α : I → V) (hα : LinearIndependent k α) : PartialOrder V where
  le := WeightLE (k := k) α
  le_refl := weightLE_refl α
  le_trans := fun _ _ _ => weightLE_trans
  le_antisymm := fun _ _ => weightLE_antisymm hα

theorem weightLE_add_right {α : I → V} {μ ν : V} (h : WeightLE (k := k) α μ ν)
    (κ : V) : WeightLE (k := k) α (μ + κ) (ν + κ) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  simpa only [add_sub_add_right_eq_sub] using hc

theorem weightLE_add_simpleRoot (α : I → V) (μ : V) (i : I) :
    WeightLE (k := k) α μ (μ + α i) := by
  refine ⟨Finsupp.single i 1, ?_⟩
  simp

variable {J W : Type*} [AddCommGroup W] [Module k W]

/-- The root-order interface applied directly to a mathlib base. -/
@[instance_reducible] def rootWeightOrder {P : RootPairing J k V W} (b : P.Base) : PartialOrder V :=
  weightOrder (k := k) (fun i : b.support => P.root i) b.linearIndepOn_root

end BGG

