import BGG.Weight.WeightedMonomialSlices

/-! For a newly available variable, the zero-exponent part leaves
the old slice and a positive exponent removes one copy of the variable. -/
set_option Elab.async false
noncomputable section
namespace BGG.WeightedMonomials
open scoped Classical
variable {J ι : Type*} (d : J → ℕ) (l : ι → ℕ)
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

variable (s : Finset J) (j : J) (hj : j ∉ s) (n : ℕ)
local notation "t" => insert j s

theorem extend_injective : Function.Injective (extend d l s j n) :=
  fun _ _ h => Subtype.ext (congrArg (fun a : Slice d l (t) n => a.val) h)

theorem addExponent_injective : Function.Injective (addExponent d l s j n) := by
  intro x y he
  have ha := congrArg (fun z => z.val.1) he
  have hb := congrArg (fun z => z.val.2) he
  exact Subtype.ext (Prod.ext (add_right_cancel ha) hb)

include hj in
theorem disjoint_images (p : Slice d l s (n+d j)) (q : Slice d l (t) n) :
    extend d l s j _ p ≠ addExponent d l s j n q := by
  intro he
  have ha := congrArg (fun z => z.val.1 j) he
  change p.val.1 j = (q.val.1 + Finsupp.single j 1 : J →₀ ℕ) j at ha
  rw [zero_exponent d l s j hj _ p,Finsupp.add_apply,Finsupp.single_eq_same] at ha
  omega

include hj in
theorem card_add [Finite J] [Finite ι] (hd : ∀ j, 0 < d j) :
    Nat.card (Slice d l (t) (n+d j)) =
      Nat.card (Slice d l s (n+d j)) + Nat.card (Slice d l (t) n) := by
  let f := Sum.elim (extend d l s j (n+d j)) (addExponent d l s j n)
  have hf : Function.Bijective f := by
    constructor
    · rintro (x|x) (y|y) he
      · exact congrArg Sum.inl (extend_injective d l s j _ he)
      · exact (disjoint_images d l s j hj _ x y he).elim
      · exact (disjoint_images d l s j hj _ y x he.symm).elim
      · exact congrArg Sum.inr (addExponent_injective d l s j _ he)
    · intro p
      by_cases h : p.val.1 j = 0
      · obtain ⟨a,ha⟩ := zero_exponent_lift d l s j _ p h
        exact ⟨Sum.inl a,ha⟩
      · obtain ⟨a,ha,he,hw⟩ := subtract_exponent d l s j _ p h
        exact ⟨Sum.inr ⟨(a,p.val.2),ha,add_right_cancel hw⟩,Subtype.ext (Prod.ext he rfl)⟩
  let := finite_slice d l hd s (n+d j)
  let := finite_slice d l hd (t) n
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans Nat.card_sum

theorem card_lower (hn : n < d j) :
    Nat.card (Slice d l (t) n) = Nat.card (Slice d l s n) := by
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective (extend d l s j n)
  refine ⟨extend_injective d l s j n,fun p => zero_exponent_lift d l s j n p ?_⟩
  by_contra he
  obtain ⟨_,_,_,hw⟩ := subtract_exponent d l s j _ p he
  omega

include hj in
theorem card_recurrence [Finite J] [Finite ι] (hd : ∀ j, 0 < d j) :
    Nat.card (Slice d l (t) n) = Nat.card (Slice d l s n) +
      (if d j ≤ n then Nat.card (Slice d l (t) (n-d j)) else 0) := by
  split_ifs with hn
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm (d j),Nat.add_sub_cancel]
    exact card_add d l s j hj m hd
  · rw [add_zero,card_lower d l s j _ (lt_of_not_ge hn)]

end BGG.WeightedMonomials
