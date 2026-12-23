import BGG.Center.DotOrbit
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.Tactic.Group

/-! Minimal simple-reflection length in the actual root-system Weyl group.
This file does not assume a Coxeter presentation and does not define Bruhat order. -/
noncomputable section
namespace BGG.Weight
open Module LieAlgebra.IsKilling
open scoped Classical

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The chosen simple reflection, as an element of the full Weyl group. -/
def weylSimple (i : Δ.support) : (rootSystem H).weylGroup :=
  RootPairing.weylGroup.ofIdx (rootSystem H) i

@[simp] theorem weylSimple_inv (i : Δ.support) :
    (weylSimple H Δ i)⁻¹ = weylSimple H Δ i := by
  apply Subtype.ext
  exact RootPairing.Equiv.reflection_inv (rootSystem H) i

@[simp] theorem weylSimple_mul_self (i : Δ.support) :
    weylSimple H Δ i * weylSimple H Δ i = 1 := by
  simpa only [weylSimple_inv] using inv_mul_cancel (weylSimple H Δ i)

/-- Evaluate a list of simple roots in the actual Weyl group. -/
def weylWord (a : List Δ.support) : (rootSystem H).weylGroup :=
  (a.map (weylSimple H Δ)).prod

@[simp] theorem weylWord_nil : weylWord H Δ [] = 1 := rfl

@[simp] theorem weylWord_cons (i : Δ.support) (a : List Δ.support) :
    weylWord H Δ (i :: a) = weylSimple H Δ i * weylWord H Δ a := rfl

@[simp] theorem weylWord_append (a b : List Δ.support) :
    weylWord H Δ (a ++ b) = weylWord H Δ a * weylWord H Δ b := by
  simp [weylWord]

@[simp] theorem weylWord_reverse (a : List Δ.support) :
    weylWord H Δ a.reverse = (weylWord H Δ a)⁻¹ := by
  induction a with
  | nil => simp
  | cons i a ih => simp [List.reverse_cons, ih]

/-- Simple generation gives an actual word for every full Weyl group element. -/
theorem weylWord_surjective : Function.Surjective (weylWord H Δ) := by
  intro w
  have hw : w.val ∈ Center.simpleReflectionGroup H Δ := by
    rw [Center.simpleReflectionGroup_eq_weylGroup]
    exact w.property
  have h : ∀ g, g ∈ Center.simpleReflectionGroup H Δ →
      ∃ a : List Δ.support, (weylWord H Δ a).val = g := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨[i], by simp [weylSimple, weylWord, RootPairing.weylGroup.ofIdx]⟩
    | one => exact ⟨[], rfl⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨a, ha⟩ := ihx
      obtain ⟨b, hb⟩ := ihy
      exact ⟨a ++ b, by simp [ha, hb]⟩
    | inv x hx ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨a.reverse, by simp [ha]⟩
  obtain ⟨a, ha⟩ := h w.val hw
  exact ⟨a, Subtype.ext ha⟩

private theorem exists_weylWord_length (w : (rootSystem H).weylGroup) :
    ∃ n : ℕ, ∃ a : List Δ.support, a.length = n ∧ weylWord H Δ a = w := by
  obtain ⟨a, rfl⟩ := weylWord_surjective H Δ w
  exact ⟨a.length, a, rfl, rfl⟩

/-- Minimum number of chosen simple reflections representing an actual Weyl element. -/
def weylLength (w : (rootSystem H).weylGroup) : ℕ :=
  Nat.find (exists_weylWord_length H Δ w)

/-- A word is reduced when its number of letters is the minimum possible. -/
def WeylReduced (a : List Δ.support) : Prop :=
  weylLength H Δ (weylWord H Δ a) = a.length

theorem exists_weylReduced (w : (rootSystem H).weylGroup) :
    ∃ a : List Δ.support, WeylReduced H Δ a ∧ weylWord H Δ a = w := by
  obtain ⟨a, ha, hw⟩ := Nat.find_spec (exists_weylWord_length H Δ w)
  exact ⟨a, by simpa [WeylReduced, hw, weylLength] using ha.symm, hw⟩

theorem weylLength_word_le (a : List Δ.support) :
    weylLength H Δ (weylWord H Δ a) ≤ a.length :=
  Nat.find_min' (exists_weylWord_length H Δ _) ⟨a, rfl, rfl⟩

@[simp] theorem weylLength_one : weylLength H Δ 1 = 0 := by
  exact Nat.eq_zero_of_le_zero (weylLength_word_le H Δ [])

@[simp] theorem weylLength_eq_zero_iff (w : (rootSystem H).weylGroup) :
    weylLength H Δ w = 0 ↔ w = 1 := by
  constructor
  · intro hw
    obtain ⟨a, ha, rfl⟩ := exists_weylReduced H Δ w
    have hnil : a = [] := List.length_eq_zero_iff.mp (ha.symm.trans hw)
    simp [hnil]
  · rintro rfl; exact weylLength_one H Δ

@[simp] theorem weylLength_inv (w : (rootSystem H).weylGroup) :
    weylLength H Δ w⁻¹ = weylLength H Δ w := by
  have h : ∀ v : (rootSystem H).weylGroup,
      weylLength H Δ v⁻¹ ≤ weylLength H Δ v := by
    intro v
    obtain ⟨a, ha, rfl⟩ := exists_weylReduced H Δ v
    rw [ha]
    simpa only [weylWord_reverse, List.length_reverse] using
      weylLength_word_le H Δ a.reverse
  exact le_antisymm (h w) (by simpa using h w⁻¹)

theorem weylLength_mul_le (v w : (rootSystem H).weylGroup) :
    weylLength H Δ (v * w) ≤ weylLength H Δ v + weylLength H Δ w := by
  obtain ⟨a, ha, rfl⟩ := exists_weylReduced H Δ v
  obtain ⟨b, hb, rfl⟩ := exists_weylReduced H Δ w
  rw [ha, hb]
  simpa only [weylWord_append, List.length_append] using
    weylLength_word_le H Δ (a ++ b)

/-- Every nonidentity element admits a simple reflection which lowers its length. -/
theorem exists_weylLength_left_descent (w : (rootSystem H).weylGroup) (hw : w ≠ 1) :
    ∃ i : Δ.support, weylLength H Δ (weylSimple H Δ i * w) < weylLength H Δ w := by
  obtain ⟨a, ha, rfl⟩ := exists_weylReduced H Δ w
  cases a with
  | nil => exact (hw (weylWord_nil H Δ)).elim
  | cons i a =>
    refine ⟨i, ?_⟩
    rw [ha, weylWord_cons, ← mul_assoc, weylSimple_mul_self, one_mul]
    exact lt_of_le_of_lt (weylLength_word_le H Δ a) (by simp)

theorem exists_weylLength_right_descent (w : (rootSystem H).weylGroup) (hw : w ≠ 1) :
    ∃ i : Δ.support, weylLength H Δ (w * weylSimple H Δ i) < weylLength H Δ w := by
  obtain ⟨i, hi⟩ := exists_weylLength_left_descent H Δ w⁻¹ (by simpa using hw)
  refine ⟨i, ?_⟩
  rw [← weylLength_inv H Δ (w * weylSimple H Δ i)]
  simpa only [mul_inv_rev, weylSimple_inv, weylLength_inv] using hi

/-- Every root reflection is conjugate inside the full Weyl group to a simple reflection. -/
theorem rootReflection_weyl_conjugate_simple (i : H.root) :
    ∃ (w : (rootSystem H).weylGroup) (j : Δ.support),
      RootPairing.Equiv.reflection (rootSystem H) i =
        w.val * (weylSimple H Δ j).val * w.val⁻¹ := by
  apply Δ.induction_reflect i
  · intro j hj
    obtain ⟨w, k, hw⟩ := hj
    refine ⟨RootPairing.weylGroup.ofIdx (rootSystem H) j * w, k, ?_⟩
    rw [Center.rootAutomorphism_reflection_conjugate]
    change _ = (RootPairing.Equiv.reflection (rootSystem H) j * w.val) *
      (weylSimple H Δ k).val * (RootPairing.Equiv.reflection (rootSystem H) j * w.val)⁻¹
    rw [mul_inv_rev, RootPairing.Equiv.reflection_inv, hw]
    group
  · intro j hj
    exact ⟨1, ⟨j, hj⟩, by simp [weylSimple, RootPairing.weylGroup.ofIdx]⟩
  · intro j k hj hk
    obtain ⟨w, l, hw⟩ := hj
    refine ⟨RootPairing.weylGroup.ofIdx (rootSystem H) k * w, l, ?_⟩
    rw [Center.rootAutomorphism_reflection_conjugate]
    change _ = (RootPairing.Equiv.reflection (rootSystem H) k * w.val) *
      (weylSimple H Δ l).val * (RootPairing.Equiv.reflection (rootSystem H) k * w.val)⁻¹
    rw [mul_inv_rev, RootPairing.Equiv.reflection_inv, hw]
    group

/-- A simple reflection is not the identity: it changes its simple root's height from 1 to -1. -/
theorem weylSimple_ne_one (i : Δ.support) : weylSimple H Δ i ≠ 1 := by
  intro h
  have hi := congrArg (fun w : (rootSystem H).weylGroup =>
    (rootSystem H).weylGroupToPerm w i.val) h
  change (rootSystem H).reflectionPerm i.val i.val = i.val at hi
  have ht := Δ.height_reflectionPerm_self i.val
  change Δ.height ((rootSystem H).reflectionPerm i.val i.val) = -Δ.height i.val at ht
  rw [hi, Δ.height_one_of_mem_support i.property] at ht
  norm_num at ht

@[simp] theorem weylLength_simple (i : Δ.support) :
    weylLength H Δ (weylSimple H Δ i) = 1 := by
  have hle : weylLength H Δ (weylSimple H Δ i) ≤ 1 := by
    simpa only [weylWord_cons, weylWord_nil, mul_one, List.length_cons,
      List.length_nil] using weylLength_word_le H Δ [i]
  have hne : weylLength H Δ (weylSimple H Δ i) ≠ 0 := by
    intro hz
    exact weylSimple_ne_one H Δ i ((weylLength_eq_zero_iff H Δ _).mp hz)
  omega

theorem weylLength_eq_one_iff (w : (rootSystem H).weylGroup) :
    weylLength H Δ w = 1 ↔ ∃ i : Δ.support, w = weylSimple H Δ i := by
  constructor
  · intro hw
    obtain ⟨a, ha, rfl⟩ := exists_weylReduced H Δ w
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp (ha.symm.trans hw)
    exact ⟨i, by simp⟩
  · rintro ⟨i, rfl⟩; exact weylLength_simple H Δ i

/-- A strict simple left descent lowers length by exactly one. -/
theorem weylLength_left_descent_iff (w : (rootSystem H).weylGroup) (i : Δ.support) :
    weylLength H Δ (weylSimple H Δ i * w) < weylLength H Δ w ↔
      weylLength H Δ (weylSimple H Δ i * w) + 1 = weylLength H Δ w := by
  have hb := weylLength_mul_le H Δ (weylSimple H Δ i) (weylSimple H Δ i * w)
  simp only [← mul_assoc, weylSimple_mul_self, one_mul, weylLength_simple] at hb
  omega

/-- A positive root changes sign under a simple reflection exactly when it is that simple root. -/
theorem simpleReflection_isPos_iff {i : H.root} (hi : Δ.IsPos i) (j : Δ.support) :
    Δ.IsPos ((rootSystem H).reflectionPerm j i) ↔ i ≠ j.val := by
  constructor
  · intro h hij
    subst i
    have ht := Δ.height_reflectionPerm_self j.val
    change Δ.height ((rootSystem H).reflectionPerm j.val j.val) = -Δ.height j.val at ht
    rw [Δ.height_one_of_mem_support j.property] at ht
    rw [RootPairing.Base.isPos_iff, ht] at h
    omega
  · exact fun hij => hi.reflectionPerm j.property hij

/-- Positive roots carried to negative roots by the actual Weyl permutation action. -/
def weylInversions (w : (rootSystem H).weylGroup) : Finset H.root :=
  Finset.univ.filter (fun i => Δ.IsPos i ∧ ¬ Δ.IsPos ((rootSystem H).weylGroupToPerm w i))

@[simp] theorem mem_weylInversions (w : (rootSystem H).weylGroup) (i : H.root) :
    i ∈ weylInversions H Δ w ↔
      Δ.IsPos i ∧ ¬ Δ.IsPos ((rootSystem H).weylGroupToPerm w i) := by
  simp [weylInversions]

@[simp] theorem weylInversions_one : weylInversions H Δ 1 = ∅ := by
  ext i
  simp

/-- The only positive root reversed by a simple reflection is its own simple root. -/
@[simp] theorem weylInversions_simple (j : Δ.support) :
    weylInversions H Δ (weylSimple H Δ j) = {j.val} := by
  ext i
  rw [mem_weylInversions, Finset.mem_singleton]
  change (Δ.IsPos i ∧ ¬ Δ.IsPos ((rootSystem H).reflectionPerm j i)) ↔ i = j.val
  constructor
  · rintro ⟨hi, hn⟩
    exact not_not.mp ((simpleReflection_isPos_iff H Δ hi j).not.mp hn)
  · rintro rfl
    have hj := Δ.isPos_of_mem_support j.property
    exact ⟨hj, (simpleReflection_isPos_iff H Δ hj j).not.mpr (by simp)⟩

/-- Length equals the positive-root inversion count for each simple reflection. -/
theorem weylLength_simple_eq_card_inversions (j : Δ.support) :
    weylLength H Δ (weylSimple H Δ j) = (weylInversions H Δ (weylSimple H Δ j)).card := by
  simp

end BGG.Weight



