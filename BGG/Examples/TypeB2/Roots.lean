import BGG.Weight.IntegralRootBase
import Mathlib.Tactic.Module

/-! Deriving the rank-two B₂ root list directly from its two Cartan integers (§3.4). -/
set_option Elab.async false
noncomputable section
namespace BGG.Examples.TypeB2
open Module LieAlgebra.IsKilling BGG.Weight
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local notation "Φ" => rootSystem H
local notation "s" => RootPairing.reflectionPerm (Φ)
local notation "r" => RootPairing.root (Φ)
local notation "c" => RootPairing.coroot (Φ)
variable {α β : H.root}

/-- The Cartan-matrix specification, with α short and β long. -/
structure IsB2 (α β : H.root) : Prop where
  support : ∀ a, a ∈ Δ.support ↔ a = α ∨ a = β
  short_long : (Φ).pairing α β = -1
  long_short : (Φ).pairing β α = -2

def opposite (a : H.root) : H.root := s a a

@[simp] theorem opposite_root (a : H.root) : r (opposite H a) = -(r a) := by
  rw [opposite,RootPairing.root_reflectionPerm,RootPairing.reflection_apply_self]

@[simp] theorem opposite_coroot (a : H.root) : c (opposite H a) = -(c a) := by
  rw [opposite,RootPairing.coroot_reflectionPerm,RootPairing.coreflection_apply_self]

@[simp] theorem opposite_opposite (a : H.root) : opposite H (opposite H a) = a := by
  apply (Φ).root.injective
  rw [opposite_root,opposite_root,neg_neg]

theorem reflect_opposite (a b : H.root) : s a (opposite H b) = opposite H (s a b) := by
  apply (Φ).root.injective
  rw [RootPairing.root_reflectionPerm,opposite_root,map_neg,opposite_root,RootPairing.root_reflectionPerm]

variable (h : IsB2 H Δ α β)
include h

theorem IsB2.short_sum : r (s β α) = r α + r β := by
  rw [RootPairing.root_reflectionPerm,RootPairing.reflection_apply_root,h.short_long,
    neg_smul,one_smul,sub_neg_eq_add]

theorem IsB2.highest : r (s α β) = (2:K) • r α + r β := by
  rw [RootPairing.root_reflectionPerm,RootPairing.reflection_apply_root,h.long_short,
    neg_smul,sub_neg_eq_add,add_comm]

theorem IsB2.short_sum_coroot : c (s β α) = c α + (2:K) • c β := by
  rw [RootPairing.coroot_reflectionPerm,RootPairing.coreflection_apply_coroot,h.long_short,
    neg_smul,sub_neg_eq_add]

theorem IsB2.highest_coroot : c (s α β) = c α + c β := by
  rw [RootPairing.coroot_reflectionPerm,RootPairing.coreflection_apply_coroot,h.short_long,
    neg_smul,one_smul,sub_neg_eq_add,add_comm]

theorem IsB2.fix_sum : s α (s β α) = s β α := by
  apply (Φ).root.injective
  rw [RootPairing.root_reflectionPerm,h.short_sum H Δ,map_add,
    RootPairing.reflection_apply_self,RootPairing.reflection_apply_root,h.long_short]
  module

theorem IsB2.fix_highest : s β (s α β) = s α β := by
  apply (Φ).root.injective
  rw [RootPairing.root_reflectionPerm,h.highest H Δ,map_add,map_smul,
    RootPairing.reflection_apply_self,RootPairing.reflection_apply_root,h.short_long]
  module

def Along (a b : H.root) : Prop := a = b ∨ a = opposite H b

omit h in
theorem along_opp {a b : H.root} (ha : Along H a b) : Along H (opposite H a) b := by
  rcases ha with rfl|rfl
  · exact .inr rfl
  · exact .inl (opposite_opposite H _)

omit h in
theorem along_reflect (j : H.root) {a b : H.root} (ha : Along H a b) :
    Along H (s j a) (s j b) := by
  rcases ha with rfl|rfl
  · exact .inl rfl
  · exact .inr (reflect_opposite H _ _)

omit h in
theorem along_opp_right {a b : H.root} (ha : Along H a (opposite H b)) :
    Along H a b := by
  rcases ha with h'|h'
  · exact .inr h'
  · exact .inl (h'.trans (opposite_opposite H _))

/-- No other roots occur. The short lines are α and α+β. -/
theorem IsB2.exhaustive (a : H.root) :
    Along H a α ∨ Along H a (s β α) ∨ Along H a β ∨ Along H a (s α β) := by
  induction a using Δ.induction_reflect with
  | h₀ a ha =>
    exact ha.imp (along_opp H) (fun h' => h'.imp (along_opp H) (fun h'' => h''.imp (along_opp H) (along_opp H)))
  | h₁ a ha =>
    rcases (h.support a).mp ha with rfl|rfl
    · exact .inl (.inl rfl)
    · exact .inr (.inr (.inl (.inl rfl)))
  | h₂ a j ha hj =>
    rcases (h.support j).mp hj with hj'|hj' <;> subst j
    · rcases ha with h'|h'|h'|h'
      · exact .inl (along_opp_right H (along_reflect H _ h'))
      · exact .inr (.inl (by simpa only [h.fix_sum H Δ] using along_reflect H α h'))
      · exact .inr (.inr (.inr (along_reflect H _ h')))
      · exact .inr (.inr (.inl (by simpa using along_reflect H α h')))
    · rcases ha with h'|h'|h'|h'
      · exact .inr (.inl (along_reflect H _ h'))
      · exact .inl (by simpa using along_reflect H β h')
      · exact .inr (.inr (.inl (along_opp_right H (along_reflect H _ h'))))
      · exact .inr (.inr (.inr (by simpa only [h.fix_highest H Δ] using along_reflect H β h')))

end BGG.Examples.TypeB2
