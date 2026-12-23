import BGG.Weight.WeylCoxeterPresentation
import BGG.Weight.WeylBruhat

noncomputable section
namespace BGG.WeylCoxeterPresentation
open LieAlgebra.IsKilling BGG.Weight
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
-- Evaluate abstract words using the Coxeter system of the presentation.
local notation "πw" => weylWord H Δ

/-- Two distinct initial descents admit full alternating prefixes with the same tail.
Reversing mathlib's braid words makes the specified initial letter explicit. -/
def JointPrefix : Prop :=
  ∀ (i j : Δ.support) (a b : List Δ.support), i ≠ j →
    WeylReduced H Δ (i::a) → WeylReduced H Δ (j::b) → πw (i::a) = πw (j::b) →
    ∃ p q t : List Δ.support,
      i::p = (CoxeterSystem.braidWord (matrix H Δ) j i).reverse ++ t ∧
      j::q = (CoxeterSystem.braidWord (matrix H Δ) i j).reverse ++ t ∧
      WeylReduced H Δ (i::p) ∧ WeylReduced H Δ (j::q) ∧
      πw (i::p) = πw (i::a) ∧ πw (j::q) = πw (j::b)

theorem reduced_wordProd_eq (hp : JointPrefix H Δ) (a b : List Δ.support)
    (ha : WeylReduced H Δ a) (hb : WeylReduced H Δ b) (he : πw a = πw b) :
    ((matrix H Δ).toCoxeterSystem.wordProd) a = ((matrix H Δ).toCoxeterSystem.wordProd) b := by
  have hl : a.length = b.length := ha.symm.trans ((congrArg (weylLength H Δ) he).trans hb)
  match a, b with
  | [], [] => rfl
  | [], _::_ => simp at hl
  | _::_, [] => simp at hl
  | i::a, j::b =>
    have matchHead (k : Δ.support) (s t : List Δ.support)
        (hs : WeylReduced H Δ (k::s)) (ht : WeylReduced H Δ (k::t))
        (hw : πw (k::s) = πw (k::t)) (hm : s.length < (i::a).length) :
        ((matrix H Δ).toCoxeterSystem.wordProd) (k::s) = ((matrix H Δ).toCoxeterSystem.wordProd) (k::t) := by
      simp only [weylWord_cons, mul_left_cancel_iff] at hw
      simp only [CoxeterSystem.wordProd_cons]
      exact congrArg _ (reduced_wordProd_eq hp s t (weylReduced_tail H Δ hs)
        (weylReduced_tail H Δ ht) hw)
    by_cases hij : i = j
    · subst j; exact matchHead i a b ha hb he (by simp)
    obtain ⟨p,q,t,hp₁,hp₂,hr₁,hr₂,hw₁,hw₂⟩ := hp i j a b hij ha hb he
    have hm : b.length < (i::a).length := by simp_all
    calc
      _ = ((matrix H Δ).toCoxeterSystem.wordProd) (i::p) := matchHead i a p ha hr₁ hw₁.symm (by simp)
      _ = ((matrix H Δ).toCoxeterSystem.wordProd) (j::q) := by
        rw [hp₁,hp₂]
        simp only [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_reverse,
          (matrix H Δ).toCoxeterSystem.wordProd_braidWord_eq j i]
      _ = _ := (matchHead j b q hb hr₂ hw₂.symm hm).symm
termination_by a.length
decreasing_by omega

theorem reduce_word_preserving_abstract (hp : JointPrefix H Δ) (a : List Δ.support) :
    ∃ b, WeylReduced H Δ b ∧ ((matrix H Δ).toCoxeterSystem.wordProd) a = ((matrix H Δ).toCoxeterSystem.wordProd) b := by
  induction a with
  | nil => exact ⟨[], by simp [WeylReduced], rfl⟩
  | cons i a ih =>
    obtain ⟨b,hb,hab⟩ := ih
    have hlb : weylLength H Δ (πw b) = b.length := hb
    rcases weylLength_simple_mul H Δ (πw b) i with hu | hd
    · exact ⟨i::b, by simpa only [WeylReduced, weylWord_cons, List.length_cons, hlb] using hu,
        by simp only [CoxeterSystem.wordProd_cons, hab]⟩
    obtain ⟨c,hc,hcw⟩ := exists_weylReduced H Δ (weylSimple H Δ i * πw b)
    have he : πw (i::c) = πw b := by rw [weylWord_cons,hcw,← mul_assoc,weylSimple_mul_self,one_mul]
    have hr : WeylReduced H Δ (i::c) := by
      change weylLength H Δ (πw (i::c)) = c.length+1
      rw [he,← hc,hcw]; exact hd.symm
    have hh := reduced_wordProd_eq H Δ hp b (i::c) hb hr he.symm
    exact ⟨c,hc,by rw [CoxeterSystem.wordProd_cons,hab,hh,CoxeterSystem.wordProd_cons,
      CoxeterSystem.simple_mul_simple_cancel_left]⟩

theorem toWeyl_injective_of_jointPrefix (hp : JointPrefix H Δ) :
    Function.Injective (toWeyl H Δ) := by
  intro x y h
  obtain ⟨a,rfl⟩ := (matrix H Δ).toCoxeterSystem.wordProd_surjective x
  obtain ⟨b,rfl⟩ := (matrix H Δ).toCoxeterSystem.wordProd_surjective y
  obtain ⟨c,hc,hac⟩ := reduce_word_preserving_abstract H Δ hp a
  obtain ⟨d,hd,hbd⟩ := reduce_word_preserving_abstract H Δ hp b
  rw [hac,hbd] at h ⊢
  rw [toWeyl_word,toWeyl_word] at h
  exact reduced_wordProd_eq H Δ hp c d hc hd h

end BGG.WeylCoxeterPresentation
