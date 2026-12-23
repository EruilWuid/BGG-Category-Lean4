import BGG.Weight.WeylDividedDifferenceBraid
import BGG.Weight.WeylCoxeterFaithful

/-! The actual polynomial divided differences depend only on the reduced Weyl product. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight CoxeterSystem
open WeylCoxeterPresentation

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "D" => dividedDifferenceWord H Δ
local notation "π" => weylWord H Δ
local notation "len" => weylLength H Δ
local notation "s" => weylSimple H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

/-- Reduced expressions of the same actual Weyl element give the same composed operator on reversed words. -/
private theorem reverseDividedDifference_eq (a b : List Δ.support)
    (ha : WeylReduced H Δ a) (hb : WeylReduced H Δ b) (he : π a = π b) :
    D a.reverse = D b.reverse := by
  have hl : a.length = b.length := ha.symm.trans ((congrArg (weylLength H Δ) he).trans hb)
  match a,b with
  | [], [] => rfl
  | [], _::_ => simp at hl
  | _::_, [] => simp at hl
  | i::a, j::b =>
    have matchHead (k : Δ.support) (c d : List Δ.support)
        (hc : WeylReduced H Δ (k::c)) (hd : WeylReduced H Δ (k::d))
        (hw : π (k::c) = π (k::d)) (hm : c.length < (i::a).length) :
        D (k::c).reverse = D (k::d).reverse := by
      simp only [weylWord_cons,mul_left_cancel_iff] at hw
      apply LinearMap.ext
      intro p
      rw [List.reverse_cons,List.reverse_cons,dividedDifferenceWord_append,dividedDifferenceWord_append,
        reverseDividedDifference_eq c d (weylReduced_tail H Δ hc) (weylReduced_tail H Δ hd) hw]
    by_cases hij : i=j
    · subst j; exact matchHead i a b ha hb he (by simp)
    obtain ⟨p,q,t,hp,hq,hr₁,hr₂,hw₁,hw₂⟩ := actual_jointPrefix H Δ i j a b hij ha hb he
    have hm : b.length < (i::a).length := by simp_all
    calc
      _ = D (i::p).reverse := matchHead i a p ha hr₁ hw₁.symm (by simp)
      _ = D (j::q).reverse := by
        rw [hp,hq,List.reverse_append,List.reverse_append,List.reverse_reverse,List.reverse_reverse]
        apply LinearMap.ext
        intro v
        rw [dividedDifferenceWord_append,dividedDifferenceWord_append,dividedDifference_braid H Δ j i]
      _ = _ := (matchHead j b q hb hr₂ hw₂.symm hm).symm
termination_by a.length
decreasing_by omega

/-- The actual divided-difference operator of a reduced word is independent of that word. -/
theorem dividedDifferenceWord_eq_of_reduced (a b : List Δ.support)
    (ha : WeylReduced H Δ a) (hb : WeylReduced H Δ b) (he : π a = π b) : D a = D b := by
  have hrev (c : List Δ.support) (hc : WeylReduced H Δ c) : WeylReduced H Δ c.reverse := by
    change len (π c.reverse) = c.reverse.length
    rw [weylWord_reverse,weylLength_inv,List.length_reverse]
    exact hc
  have he' : π a.reverse = π b.reverse := by rw [weylWord_reverse,weylWord_reverse,he]
  simpa only [List.reverse_reverse] using
    reverseDividedDifference_eq H Δ a.reverse b.reverse (hrev a ha) (hrev b hb) he'

/-- The actual divided-difference operator of every nonreduced word is zero. -/
theorem dividedDifferenceWord_eq_zero_of_not_reduced (a : List Δ.support) (ha : ¬ WeylReduced H Δ a) :
    D a = 0 := by
  induction a with
  | nil => exact False.elim (ha (by simp [WeylReduced]))
  | cons i a ih =>
    by_cases hr : WeylReduced H Δ a
    · rcases weylLength_simple_mul H Δ (π a) i with hu | hd
      · have hlen : len (π a) = a.length := hr
        exact False.elim (ha (by simpa only [WeylReduced,weylWord_cons,List.length_cons,hlen] using hu))
      obtain ⟨b,hb,he⟩ := exists_weylReduced H Δ (s i*π a)
      have h : π (i::b) = π a := by rw [weylWord_cons,he,← mul_assoc,weylSimple_mul_self,one_mul]
      have h' : WeylReduced H Δ (i::b) := by
        change len (π (i::b)) = b.length+1
        rw [h,← hb,he]
        exact hd.symm
      have hD := dividedDifferenceWord_eq_of_reduced H Δ a (i::b) hr h' h.symm
      apply LinearMap.ext
      intro p
      rw [dividedDifferenceWord_cons,hD,dividedDifferenceWord_cons,dividedDifference_squared]
      rfl
    · apply LinearMap.ext
      intro p
      rw [dividedDifferenceWord_cons,ih hr,LinearMap.zero_apply,map_zero]

/-- The polynomial nil-Coxeter operator attached to a native Weyl element. -/
def weylDividedDifference (w : W) : A →ₗ[K] A := D (exists_weylReduced H Δ w).choose

theorem weylDividedDifference_eq_word (a : List Δ.support) (ha : WeylReduced H Δ a) :
    weylDividedDifference H Δ (π a) = D a :=
  dividedDifferenceWord_eq_of_reduced H Δ _ a (exists_weylReduced H Δ (π a)).choose_spec.1
    ha (exists_weylReduced H Δ (π a)).choose_spec.2

/-- Composition is the Weyl product when lengths add and is zero otherwise. -/
theorem weylDividedDifference_comp (w v : W) :
    (weylDividedDifference H Δ w).comp (weylDividedDifference H Δ v) =
      if len (w*v) = len w+len v then weylDividedDifference H Δ (w*v) else 0 := by
  obtain ⟨a,ha,rfl⟩ := exists_weylReduced H Δ w
  obtain ⟨b,hb,rfl⟩ := exists_weylReduced H Δ v
  have hab : WeylReduced H Δ (a++b) ↔ len (π a*π b) = len (π a)+len (π b) := by
    change len (π (a++b)) = (a++b).length ↔ _
    rw [weylWord_append,List.length_append,← ha,← hb]
  have he : (D a).comp (D b) = D (a++b) := by
    apply LinearMap.ext
    intro p
    exact (dividedDifferenceWord_append H Δ a b p).symm
  rw [weylDividedDifference_eq_word H Δ a ha,weylDividedDifference_eq_word H Δ b hb,he]
  by_cases h : len (π a*π b) = len (π a)+len (π b)
  · rw [if_pos h,← weylWord_append,weylDividedDifference_eq_word H Δ (a++b) (hab.mpr h)]
  · rw [if_neg h,dividedDifferenceWord_eq_zero_of_not_reduced H Δ (a++b) (mt hab.mp h)]

end BGG.Center.WeylReflectionPolynomial
