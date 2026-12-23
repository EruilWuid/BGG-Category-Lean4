import BGG.Weight.LongestWeyl

/-! Standard parabolic subgroups of a finite crystallographic root
pairing. We keep the ambient word length and prove that a minimum
word in the restricted letters also has that length. -/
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


theorem length_one : ℓ 1 = 0 := by rw [length_eq_card_inversions,inversions_one,Finset.card_empty]

theorem length_zero (w : W) (hw : ℓ w = 0) : w = 1 := by
  obtain ⟨a,ha,hl⟩ := exists_length_word P B w
  rw [hw,List.length_eq_zero_iff] at hl
  subst a
  exact ha.symm

include B in
theorem finite_group : Finite (W) := by
  apply Finite.of_injective (σ)
  apply (injective_iff_map_eq_one (σ)).mpr
  intro u hu
  apply length_zero P B
  have he : inversions P B u = ∅ := by ext i;simp [hu]
  rw [length_eq_card_inversions,he,Finset.card_empty]

theorem simple_rise (w : W) (i : B.support) (hp : B.IsPos (σ w i)) :
    ℓ (w * s i) = ℓ w + 1 := by
  simp only [length_eq_card_inversions]
  exact card_inversions_mul_simple_of_isPos P B w i hp

theorem simple_fall (w : W) (i : B.support) (hp : ¬ B.IsPos (σ w i)) :
    ℓ (w * s i) + 1 = ℓ w := by
  simp only [length_eq_card_inversions]
  exact card_inversions_mul_simple_of_not_isPos P B w i hp

variable (I : Finset B.support)

def subgroup : Subgroup (W) := Subgroup.closure ((s) '' (I : Set B.support))

local notation "WI" => subgroup P B I

def generator (i : I) : WI :=
  ⟨s i.val,Subgroup.subset_closure ⟨i.val,i.property,rfl⟩⟩

def rank (x : WI) := ℓ x.val

local notation "sI" => generator P B I
local notation "ht" => rank P B I

instance finite_parabolic : Finite (WI) := by
  let := finite_group P B
  infer_instance

instance fintype_parabolic : Fintype (WI) := Fintype.ofFinite _

theorem generator_square (i : I) : sI i * sI i = 1 :=
  Subtype.ext (simple_mul_self P B _)

theorem in_subgroup_iff (w : W) : w ∈ (WI) ↔
    ∃ a : List B.support, (∀ i ∈ a, i ∈ I) ∧ word P B a = w := by
  constructor
  · intro hw
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      exact ⟨[i],by simpa using hi,by simp⟩
    | one => exact ⟨[],by simp,rfl⟩
    | mul _ _ _ _ hx hy =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      exact ⟨a++b,fun i hi => (List.mem_append.mp hi).elim (ha i) (hb i),word_append _ _ _ _⟩
    | inv _ _ hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      exact ⟨a.reverse,fun i hi => ha i (List.mem_reverse.mp hi),word_reverse P B a⟩
  · rintro ⟨a,ha,rfl⟩
    induction a with
    | nil => exact (WI).one_mem
    | cons i a ih =>
      exact (WI).mul_mem (Subgroup.subset_closure ⟨i,ha _ (List.mem_cons_self),rfl⟩)
        (ih fun j hj => ha j (List.mem_cons_of_mem _ hj))

theorem reduced_word (w : WI) :
    ∃ a : List B.support, (∀ i ∈ a, i ∈ I) ∧ word P B a = w.val ∧ a.length = ht w := by
  have aux (x : W) (hx : x ∈ (WI)) :
      ∃ a : List B.support, (∀ i ∈ a, i ∈ I) ∧ word P B a = x ∧ a.length = ℓ x := by
    have h : ∃ n : ℕ, ∃ a : List B.support, (∀ i ∈ a, i ∈ I) ∧ word P B a = x ∧ a.length = n := by
      obtain ⟨a,ha,he⟩ := (in_subgroup_iff P B I x).mp hx
      exact ⟨_,a,ha,he,rfl⟩
    obtain ⟨a,ha,hx',hl⟩ := Nat.find_spec h
    have hm (b : List B.support) (hb : ∀ i ∈ b, i ∈ I) (he : word P B b = word P B a) :
        a.length ≤ b.length := by
      rw [hl]
      exact Nat.find_min' h ⟨b,hb,he.trans hx',rfl⟩
    refine ⟨a,ha,hx',?_⟩
    rw [← hx']
    clear h hl hx' hx x
    induction a with
    | nil => exact (length_one P B).symm
    | cons i a ih =>
      have ht' : ∀ j ∈ a, j ∈ I := fun j hj => ha j (List.mem_cons_of_mem i hj)
      have hm' (b : List B.support) (hb : ∀ j ∈ b, j ∈ I) (he : word P B b = word P B a) :
          a.length ≤ b.length := by
        have hh := hm (i::b) (by simpa using And.intro (ha i List.mem_cons_self) hb)
          (by rw [word_cons,word_cons,he])
        simpa only [List.length_cons,add_le_add_iff_right] using hh
      have hh := ih ht' hm'
      have hp : B.IsPos (σ (word P B a)⁻¹ i) := by
        by_contra hn
        obtain ⟨b,hb,hb',he⟩ := root_exchange P B a.reverse i
          (B.isPos_of_mem_support i.property) (by simpa only [word_reverse] using hn)
        have he' : word P B b.reverse = word P B (i::a) := by
          rw [word_reverse,he,word_reverse,mul_inv_rev,inv_inv,word_cons]
          change (s i)⁻¹ * word P B a = s i * word P B a
          rw [simple_inv]
        have hs := hm b.reverse (fun j hj => ht' j (List.mem_reverse.mp (hb.subset (List.mem_reverse.mp hj)))) he'
        simp only [List.length_reverse,List.length_cons] at hs hb'
        omega
      have hf := simple_rise P B (word P B a)⁻¹ i hp
      rw [← length_inv P B ((word P B a)⁻¹ * s i),mul_inv_rev,simple_inv,inv_inv,length_inv] at hf
      rw [List.length_cons,word_cons,hf,hh]
  exact aux w.val w.property

end BGG.RootWords.Parabolic
