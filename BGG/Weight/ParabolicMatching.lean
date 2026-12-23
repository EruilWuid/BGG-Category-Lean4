import BGG.Weight.ParabolicReflections
import BGG.Weight.BruhatMatchingSigns

/-! Right multiplication by a simple generator gives a matching of
the parabolic Bruhat graph. On each other reflection step it preserves
the orientation, although the length gap can change. -/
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

variable (I : Finset B.support)
local notation "WI" => subgroup P B I
local notation "sI" => generator P B I
local notation "ht" => rank P B I

local notation "edge" => Cover P B I
local notation "step" => Step P B I
local notation "below" => Below P B I


theorem pair_twice (x : WI) (i : I) : x * sI i * sI i = x := by
  rw [mul_assoc,generator_square,mul_one]

theorem cover_up (x : WI) (i : I) (hp : B.IsPos (σ x.val i.val)) :
    edge x (x*sI i) := by
  have hl : ht (x*sI i) = ht x + 1 := simple_rise P B _ _ hp
  refine ⟨step_of_reflection P B I _ hp ?_ (by omega),hl⟩
  rw [reflection_conjugate, mul_assoc _ x.val⁻¹ x.val,inv_mul_cancel,mul_one]
  rfl

theorem cover_down (x : WI) (i : I) (hn : ¬ B.IsPos (σ x.val i.val)) :
    edge (x*sI i) x := by
  let := P.indexNeg
  have hp : B.IsPos (σ (x*sI i).val i.val) := by
    change B.IsPos (σ x.val (-i.val.val))
    rw [root_neg,RootPairing.Base.IsPos.neg_iff_not]
    exact hn
  have he := cover_up P B I _ i hp
  rw [pair_twice] at he
  exact he

theorem pair_cases (x : WI) (i : I) : edge x (x*sI i) ∨ edge (x*sI i) x := by
  by_cases hp : B.IsPos (σ x.val i.val)
  · exact Or.inl (cover_up P B I x i hp)
  · exact Or.inr (cover_down P B I x i hp)

theorem step_transport {x y : WI} (i : I) (he : step x y) :
    step (x*sI i) (y*sI i) ∨ y = x*sI i := by
  obtain ⟨a,ha,he,hp⟩ := he
  by_cases hn : σ x.val⁻¹ a = i.val.val
  · right
    have he' : a = σ x.val i.val.val := by
      rw [← hn,← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]
      rfl
    apply Subtype.ext
    rw [he,he',reflection_conjugate,mul_assoc _ x.val⁻¹ x.val,inv_mul_cancel,mul_one]
    rfl
  · left
    refine ⟨a,ha,?_,?_⟩
    · rw [Subgroup.coe_mul,Subgroup.coe_mul,he,mul_assoc]
    · change B.IsPos (σ (x.val * s i.val)⁻¹ a)
      rw [mul_inv_rev,simple_inv]
      exact (simple_isPos_iff P B hp i.val).mpr hn

theorem mixed_matched {x y : WI} (i : I) (hx : edge x (x*sI i))
    (hy : edge (y*sI i) y) (hxy : edge x y) : y = x*sI i := by
  obtain h|h := step_transport P B I i hxy.1
  · have h₁ := step_strict P B I h
    have h₂ := hx.2
    have h₃ := hy.2
    have h₄ := hxy.2
    omega
  · exact h

theorem down_transport {x y : WI} (i : I) (hx : edge (x*sI i) x)
    (hy : edge (y*sI i) y) :
    edge x y ↔ edge (x*sI i) (y*sI i) := by
  have h₁ := hx.2
  have h₂ := hy.2
  constructor
  · rintro ⟨h,hgap⟩
    refine ⟨(step_transport P B I i h).resolve_right ?_,by omega⟩
    intro he
    rw [he] at hgap
    omega
  · rintro ⟨h,hgap⟩
    obtain hi|hi := step_transport P B I i h
    · rw [pair_twice,pair_twice] at hi
      exact ⟨hi,by omega⟩
    · rw [pair_twice] at hi
      rw [hi] at hgap
      have he : y = x*sI i := by rw [← hi,pair_twice]
      rw [he] at h₂
      rw [pair_twice] at h₂
      omega

def matching (i : I) : BruhatMatching.Matching (ht) (edge) where
  pair x := x*sI i
  invol x := pair_twice P B I x i
  height e := e.2
  adjacent x := pair_cases P B I x i
  mixed := mixed_matched P B I i
  descend := down_transport P B I i

end BGG.RootWords.Parabolic
