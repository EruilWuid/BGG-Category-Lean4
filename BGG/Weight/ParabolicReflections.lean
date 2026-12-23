import BGG.Weight.ParabolicWord

/-! Orient each reflection edge by root signs. Every downward move
from a standard parabolic element stays inside that subgroup. -/
set_option Elab.async false
noncomputable section
namespace BGG.RootWords.Parabolic
open Module
open scoped Classical
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced]
  [Fintype ι] (B : P.Base)
local notation "W" => RootPairing.weylGroup P
local notation "σ" => RootPairing.weylGroupToPerm P
local notation "s" => simple P B
local notation "t" => RootPairing.weylGroup.ofIdx P
local notation "ℓ" => length P B
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem reflection_square (a : ι) : t a * t a = 1 := by
  have hi : (t a)⁻¹ = t a := Subtype.ext (RootPairing.Equiv.reflection_inv P a)
  simpa only [hi] using inv_mul_cancel (t a)

theorem reflection_changes (a : ι) (x : W) :
    B.IsPos (σ (t a * x)⁻¹ a) ↔ ¬ B.IsPos (σ x⁻¹ a) := by
  let := P.indexNeg
  have hi : (t a)⁻¹ = t a := Subtype.ext (RootPairing.Equiv.reflection_inv P a)
  rw [mul_inv_rev,hi]
  change B.IsPos (σ x⁻¹ (-a)) ↔ _
  rw [root_neg,RootPairing.Base.IsPos.neg_iff_not]

theorem reflection_shorter (a : ι) (ha : B.IsPos a) (x : W)
    (hn : ¬B.IsPos (σ x⁻¹ a)) : ℓ (t a * x) < ℓ x := by
  obtain ⟨u,hu,hl⟩ := exists_length_word P B x⁻¹
  obtain ⟨v,_,hv,he⟩ := root_exchange P B u a ha (hu.symm ▸ hn)
  have hi : (t a)⁻¹ = t a := Subtype.ext (RootPairing.Equiv.reflection_inv P a)
  have h := length_le_word P B v
  rw [he,hu] at h
  rw [← length_inv,mul_inv_rev,hi]
  rw [length_inv] at hl
  omega

theorem reflection_longer (a : ι) (ha : B.IsPos a) (x : W)
    (hp : B.IsPos (σ x⁻¹ a)) : ℓ x < ℓ (t a*x) := by
  have h := reflection_shorter P B a ha (t a*x) ((reflection_changes P B a x).not.mpr (not_not.mpr hp))
  rw [← mul_assoc,reflection_square,one_mul] at h
  exact h

variable (I : Finset B.support)
local notation "WI" => subgroup P B I
local notation "sI" => generator P B I
local notation "ht" => rank P B I

theorem reflection_mem (a : ι) (ha : B.IsPos a) (x : WI)
    (hn : ¬ B.IsPos (σ x.val⁻¹ a)) : t a * x.val ∈ (WI) := by
  obtain ⟨u,hu,he⟩ := (in_subgroup_iff P B I x.val⁻¹).mp ((WI).inv_mem x.property)
  obtain ⟨v,hv,_,he'⟩ := root_exchange P B u a ha (by rw [he];exact hn)
  apply (in_subgroup_iff P B I _).mpr
  have hi : (t a)⁻¹ = t a := Subtype.ext (RootPairing.Equiv.reflection_inv P a)
  exact ⟨v.reverse,fun j hj => hu j (hv.subset (List.mem_reverse.mp hj)),
    by rw [word_reverse,he',he,mul_inv_rev,hi,inv_inv]⟩

def Step (x y : WI) : Prop :=
  ∃ a : ι, B.IsPos a ∧ y.val = t a * x.val ∧ B.IsPos (σ x.val⁻¹ a)

def Cover (x y : WI) : Prop := Step P B I x y ∧ ht y = ht x + 1

def Below := Relation.ReflTransGen (Step P B I)

theorem step_strict {x y : WI} (h : Step P B I x y) : ht x < ht y := by
  obtain ⟨a,ha,he,hp⟩ := h
  rw [rank,rank,he]
  exact reflection_longer P B a ha _ hp

theorem below_rank {x y : WI} (h : Below P B I x y) : x = y ∨ ht x < ht y := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
    have ht' := step_strict P B I hs
    rcases ih with h|h
    · exact Or.inr (h.symm ▸ ht')
    · exact Or.inr (h.trans ht')

theorem step_of_reflection {x y : WI} (a : ι) (ha : B.IsPos a) (he : y.val = t a * x.val)
    (hl : ht x < ht y) : Step P B I x y := by
  refine ⟨a,ha,he,?_⟩
  by_contra hn
  rw [rank,rank,he] at hl
  exact (not_lt_of_ge (reflection_shorter P B a ha _ hn).le) hl

end BGG.RootWords.Parabolic
