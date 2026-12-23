import BGG.Center.DotOrbit
import Mathlib.Tactic.Group

/-! Actual simple-root words and root-sign exchange for an arbitrary split root system. -/
noncomputable section
namespace BGG.RootWords
open Module
open scoped Classical
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced]
  [Finite ι] (B : P.Base)
local notation "W" => P.weylGroup
local notation "σ" => P.weylGroupToPerm

/-- The actual simple reflection attached to a root of the base. -/
def simple (i : B.support) : W := RootPairing.weylGroup.ofIdx P i

/-- A list is evaluated in the actual Weyl group. -/
def word (a : List B.support) : W := (a.map (simple P B)).prod

@[simp] theorem word_nil : word P B [] = 1 := rfl

@[simp] theorem word_cons (i : B.support) (a : List B.support) :
    word P B (i :: a) = simple P B i * word P B a := rfl

@[simp] theorem word_append (a b : List B.support) :
    word P B (a ++ b) = word P B a * word P B b := by simp [word]

@[simp] theorem simple_inv (i : B.support) : (simple P B i)⁻¹ = simple P B i := by
  apply Subtype.ext
  exact RootPairing.Equiv.reflection_inv P i

@[simp] theorem simple_mul_self (i : B.support) : simple P B i * simple P B i = 1 := by
  simpa only [simple_inv] using inv_mul_cancel (simple P B i)

@[simp] theorem word_reverse (a : List B.support) : word P B a.reverse = (word P B a)⁻¹ := by
  induction a with
  | nil => simp
  | cons i a ih => simp [List.reverse_cons, ih]

/-- Simple roots of this actual base generate every root reflection. -/
theorem reflection_reflection_conjugate (i j : ι) :
    RootPairing.Equiv.reflection P (P.reflectionPerm j i) =
      RootPairing.Equiv.reflection P j * RootPairing.Equiv.reflection P i *
        RootPairing.Equiv.reflection P j := by
  apply RootPairing.Equiv.weightHom_injective P
  simp only [map_mul,RootPairing.Equiv.weightHom_apply,
    RootPairing.Equiv.reflection_weightEquiv,RootPairing.reflection_reflectionPerm]

/-- Simple roots of this actual base generate every root reflection. -/
theorem reflection_mem_simpleClosure (a : ι) :
    RootPairing.Equiv.reflection P a ∈ Subgroup.closure
      (Set.range (fun i : B.support => RootPairing.Equiv.reflection P i)) := by
  apply B.induction_reflect a
  · intro i hi
    rw [reflection_reflection_conjugate]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hi hi) hi
  · intro i hi
    exact Subgroup.subset_closure ⟨⟨i,hi⟩,rfl⟩
  · intro i j hi hj
    rw [reflection_reflection_conjugate]
    have hj' : RootPairing.Equiv.reflection P j ∈ Subgroup.closure
        (Set.range (fun i : B.support => RootPairing.Equiv.reflection P i)) :=
      Subgroup.subset_closure ⟨⟨j,hj⟩,rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hj' hi) hj'

/-- Every genuine Weyl element is represented by a word in this base. -/
theorem word_surjective : Function.Surjective (word P B) := by
  intro w
  have hw : w.val ∈ Subgroup.closure
      (Set.range (fun i : B.support => RootPairing.Equiv.reflection P i)) := by
    apply (show P.weylGroup ≤ Subgroup.closure
      (Set.range (fun i : B.support => RootPairing.Equiv.reflection P i)) from ?_) w.property
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact reflection_mem_simpleClosure P B i
  have h : ∀ g, g ∈ Subgroup.closure
      (Set.range (fun i : B.support => RootPairing.Equiv.reflection P i)) →
      ∃ a : List B.support, (word P B a).val = g := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨[i], by simp [simple,word,RootPairing.weylGroup.ofIdx]⟩
    | one => exact ⟨[],rfl⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨a,ha⟩ := ihx
      obtain ⟨b,hb⟩ := ihy
      exact ⟨a ++ b, by simp [ha,hb]⟩
    | inv x hx ih =>
      obtain ⟨a,ha⟩ := ih
      exact ⟨a.reverse, by simp [ha]⟩
  obtain ⟨a,ha⟩ := h w.val hw
  exact ⟨a,Subtype.ext ha⟩

/-- Conjugation transports the actual root reflection. -/
theorem reflection_conjugate (w : W) (i : ι) :
    RootPairing.weylGroup.ofIdx P (σ w i) = w * RootPairing.weylGroup.ofIdx P i * w⁻¹ := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv,
    RootPairing.weylGroup.ofIdx, RootPairing.Equiv.weightHom_apply,
    RootPairing.Equiv.reflection_weightEquiv]
  apply LinearEquiv.ext
  intro x
  change P.reflection (w.val.indexEquiv i) x =
    w.val.weightEquiv (P.reflection i (w.val.weightEquiv.symm x))
  rw [w.val.weightEquiv_reflection]
  simp

/-- A simple reflection sends only its own positive root to a negative root. -/
theorem simple_isPos_iff {i : ι} (hi : B.IsPos i) (j : B.support) :
    B.IsPos (P.reflectionPerm j i) ↔ i ≠ j.val := by
  constructor
  · intro h hij
    subst i
    have ht := B.height_reflectionPerm_self j.val
    change B.height (P.reflectionPerm j.val j.val) = -B.height j.val at ht
    rw [B.height_one_of_mem_support j.property] at ht
    rw [RootPairing.Base.isPos_iff, ht] at h
    omega
  · exact fun hij => hi.reflectionPerm j.property hij

/-- Root-sign exchange deletes a letter from an actual word. -/
theorem root_exchange (a : List B.support) (i : ι)
    (hi : B.IsPos i) (hneg : ¬ B.IsPos (σ (word P B a) i)) :
    ∃ b : List B.support, b.Sublist a ∧ b.length + 1 = a.length ∧
      word P B b = word P B a * RootPairing.weylGroup.ofIdx P i := by
  induction a with
  | nil => simp at hneg; exact (hneg hi).elim
  | cons j a ih =>
    by_cases hpos : B.IsPos (σ (word P B a) i)
    · have hj : σ (word P B a) i = j.val := by
        have hn : ¬ B.IsPos (P.reflectionPerm j (σ (word P B a) i)) := hneg
        exact not_not.mp ((simple_isPos_iff P B hpos j).not.mp hn)
      refine ⟨a,List.sublist_cons_self _ _,by simp,?_⟩
      have hc := reflection_conjugate P (word P B a) i
      rw [hj] at hc
      change simple P B j = word P B a * RootPairing.weylGroup.ofIdx P i * (word P B a)⁻¹ at hc
      have hc' : word P B a * RootPairing.weylGroup.ofIdx P i = simple P B j * word P B a := by
        rw [hc]; group
      rw [word_cons,mul_assoc,hc',← mul_assoc,simple_mul_self,one_mul]
    · obtain ⟨b,hb,hl,he⟩ := ih hpos
      exact ⟨j :: b,hb.cons_cons j,by simpa using congrArg Nat.succ hl,by
        rw [word_cons,he,word_cons,mul_assoc]⟩

/-- Every actual Weyl element has a word of minimum length. -/
theorem exists_minimal_word (w : W) :
    ∃ a : List B.support, word P B a = w ∧
      ∀ b : List B.support, word P B b = w → a.length ≤ b.length := by
  have hex : ∃ n : ℕ, ∃ a : List B.support, a.length = n ∧ word P B a = w := by
    obtain ⟨a,ha⟩ := word_surjective P B w
    exact ⟨a.length,a,rfl,ha⟩
  obtain ⟨a,ha,hw⟩ := Nat.find_spec hex
  refine ⟨a,hw,?_⟩
  intro b hb
  rw [ha]
  exact Nat.find_min' hex ⟨b,rfl,hb⟩

/-- Deleting the first letter of a minimal word leaves a minimal word. -/
theorem minimal_tail (i : B.support) (a : List B.support)
    (hmin : ∀ b : List B.support, word P B b = word P B (i :: a) →
      (i :: a).length ≤ b.length) :
    ∀ b : List B.support, word P B b = word P B a → a.length ≤ b.length := by
  intro b hb
  have h := hmin (i :: b) (by simp only [word_cons,hb])
  simpa only [List.length_cons, Nat.add_le_add_iff_right] using h

/-- The inverse tail of a minimal word sends its first simple root to a positive root. -/
theorem minimal_head_positive (i : B.support) (a : List B.support)
    (hmin : ∀ b : List B.support, word P B b = word P B (i :: a) →
      (i :: a).length ≤ b.length) :
    B.IsPos (σ (word P B a)⁻¹ i) := by
  by_contra hn
  have hn' : ¬ B.IsPos (σ (word P B a.reverse) i) := by simpa only [word_reverse] using hn
  obtain ⟨b,_,hl,he⟩ := root_exchange P B a.reverse i
    (B.isPos_of_mem_support i.property) hn'
  have he' : word P B b.reverse = word P B (i :: a) := by
    rw [word_reverse,he,word_reverse,mul_inv_rev,inv_inv,word_cons]
    change (simple P B i)⁻¹ * word P B a = simple P B i * word P B a
    rw [simple_inv]
  have hm := hmin b.reverse he'
  simp only [List.length_reverse,List.length_cons] at hl hm
  omega

/-- Actual coroot evaluation is transported by the inverse root permutation. -/
theorem coroot_smul (w : W) (x : M) (a : ι) :
    P.coroot' a (w • x) = P.coroot' (σ w⁻¹ a) x := by
  have he := w.val.toLinearMap_weightEquiv x (P.coroot a)
  have hc := RootPairing.Hom.coroot_coweightMap_apply P P a w.val.toHom
  change w.val.coweightEquiv (P.coroot a) = P.coroot (σ w⁻¹ a) at hc
  rw [hc] at he
  exact he

/-- Positive integral root steps imply descent from every actual dominant Weyl orbit point. -/
theorem dominant_orbit_relation (x : M)
    (hdom : ∀ a, B.IsPos a → ∃ n : ℕ, P.coroot' a x = (n : K))
    (R : M → M → Prop) (hrefl : ∀ y, R y y)
    (htrans : ∀ {u v z}, R u v → R v z → R u z)
    (hstep : ∀ y a, B.IsPos a → ∀ n : ℕ, P.coroot' a y = (n : K) →
      R (P.reflection a y) y) (w : W) : R (w • x) x := by
  have hall (a : List B.support)
      (hmin : ∀ b : List B.support, word P B b = word P B a → a.length ≤ b.length) :
      R (word P B a • x) x := by
    induction a with
    | nil => simpa only [word_nil,one_smul] using hrefl x
    | cons i a ih =>
      have ht := minimal_tail P B i a hmin
      have hp := minimal_head_positive P B i a hmin
      obtain ⟨n,hn⟩ := hdom _ hp
      have hc : P.coroot' i (word P B a • x) = (n : K) := by
        rw [coroot_smul]
        exact hn
      have hs := hstep (word P B a • x) i (B.isPos_of_mem_support i.property) n hc
      rw [word_cons,mul_smul]
      exact htrans hs (ih ht)
  obtain ⟨a,ha,hm⟩ := exists_minimal_word P B w
  rw [← ha]
  exact hall a (by simpa only [ha] using hm)

end BGG.RootWords
