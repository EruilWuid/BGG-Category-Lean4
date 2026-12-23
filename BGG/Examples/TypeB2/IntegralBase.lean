import BGG.Examples.TypeB2.HalfShortRoot
import Mathlib.Data.Set.Card

/-! The positive integral roots of the B₂ example form a different simple system (§3.4). -/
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

local notation "ξ" => half H α
local notation "base" => integralAmbientBase H Δ (ξ)
local notation "I" => {a : H.root // IntegralRoot H (ξ) a}

theorem opposite_not_pos {a : H.root} (ha : Δ.IsPos a) : ¬ Δ.IsPos (opposite H a) := by
  have h : Δ.height (opposite H a) = -Δ.height a := Δ.height_reflectionPerm_self a
  rw [RootPairing.Base.isPos_iff,h]
  exact not_lt_of_ge (neg_nonpos.mpr (le_of_lt ha))

variable (h : IsB2 H Δ α β)
include h

theorem IsB2.positive_integral (a : I) :
    (base).IsPos a ↔ a.val = α ∨ a.val = s β α := by
  have ha := Δ.isPos_of_mem_support ((h.support α).mpr (.inl rfl))
  have hb := Δ.isPos_of_mem_support ((h.support β).mpr (.inr rfl))
  have hg := ha.add hb (h.short_sum H Δ)
  rw [integralAmbientBase_isPos_iff]
  constructor
  · intro hp
    rcases (h.integral_iff_short H Δ _).mp a.property with h'|h'
    · rcases h' with he|he
      · exact .inl he
      · exact (opposite_not_pos H Δ ha (he ▸ hp)).elim
    · rcases h' with he|he
      · exact .inr he
      · exact (opposite_not_pos H Δ hg (he ▸ hp)).elim
  · rintro (he|he)
    · exact he.symm ▸ ha
    · exact he.symm ▸ hg

theorem IsB2.common_value (a : I) (ha : (base).IsPos a) :
    r a.val (c α + c β) = 1 := by
  have aa : r α (c α) = 2 := (Φ).root_coroot_two α
  have bb : r β (c β) = 2 := (Φ).root_coroot_two β
  have ab : r α (c β) = -1 := h.short_long
  have ba : r β (c α) = -2 := h.long_short
  rcases (h.positive_integral H Δ a).mp ha with he|he
  · rw [he,map_add,aa,ab]; ring
  · rw [he,h.short_sum H Δ,LinearMap.add_apply,map_add,map_add,aa,ab,ba,bb]; ring

/-- Each of the two positive integral roots is simple in the actual integral base. -/
theorem IsB2.integral_base (a : I) :
    a ∈ (base).support ↔ a.val = α ∨ a.val = s β α := by
  rw [← h.positive_integral H Δ]
  refine ⟨fun ha => (base).isPos_of_mem_support ha,?_⟩
  intro ha
  apply ha.induction_on_add (p := fun x => x ∈ (base).support) (fun _ hx => hx)
  intro i j k he hi hj
  have hpi := (base).isPos_of_mem_support hi
  have hpj := (base).isPos_of_mem_support hj
  have hv := h.common_value H Δ k (hpi.add hpj he)
  change r k.val = r i.val + r j.val at he
  rw [he,LinearMap.add_apply,h.common_value H Δ i hpi,h.common_value H Δ j hpj] at hv
  exact (one_ne_zero (add_left_cancel (hv.trans (add_zero _).symm))).elim

theorem IsB2.new_simple :
    (⟨s β α,h.short_sum_integral H Δ⟩ : I) ∈ (base).support ∧ s β α ∉ Δ.support := by
  refine ⟨(h.integral_base H Δ _).mpr (.inr rfl),?_⟩
  intro hg
  have hv := Δ.height_add (h.short_sum H Δ)
  rw [Δ.height_one_of_mem_support hg,Δ.height_one_of_mem_support ((h.support α).mpr (.inl rfl)),
    Δ.height_one_of_mem_support ((h.support β).mpr (.inr rfl))] at hv
  omega

/-- The inherited subsystem has exactly four roots, counted without multiplicity. -/
theorem IsB2.card_integral : Nat.card (I) = 4 := by
  let u := opposite H α
  let v := s β α
  let z := opposite H v
  have ha := Δ.isPos_of_mem_support ((h.support α).mpr (.inl rfl))
  have hv := ha.add (Δ.isPos_of_mem_support ((h.support β).mpr (.inr rfl))) (h.short_sum H Δ)
  have hau : α ≠ u := fun he => opposite_not_pos H Δ ha ((congrArg Δ.IsPos he).mp ha)
  have hav : α ≠ v := fun he => (h.new_simple H Δ).2 ((congrArg (fun y => y ∈ Δ.support) he).mp ((h.support α).mpr (.inl rfl)))
  have haz : α ≠ z := fun he => opposite_not_pos H Δ hv ((congrArg Δ.IsPos he).mp ha)
  have huv : u ≠ v := fun he => opposite_not_pos H Δ ha ((congrArg Δ.IsPos he.symm).mp hv)
  have huz : u ≠ z := fun he => hav ((opposite_opposite H α).symm.trans
    ((congrArg (opposite H) he).trans (opposite_opposite H v)))
  have hvz : v ≠ z := fun he => opposite_not_pos H Δ hv ((congrArg Δ.IsPos he).mp hv)
  let J : Finset H.root := {α,u,v,z}
  have he : {a : H.root | IntegralRoot H (ξ) a} = (J : Set H.root) := by
    ext a
    simp only [Set.mem_ofPred_eq,h.integral_iff_short H Δ,Along,J,u,v,z,Finset.mem_coe,
      Finset.mem_insert,Finset.mem_singleton,or_assoc]
  change Nat.card {a : H.root | IntegralRoot H (ξ) a} = 4
  rw [he]
  change (J : Set H.root).ncard = 4
  rw [Set.ncard_coe_finset]
  simp [J,hau,hav,haz,huv,huz,hvz]

end BGG.Examples.TypeB2
