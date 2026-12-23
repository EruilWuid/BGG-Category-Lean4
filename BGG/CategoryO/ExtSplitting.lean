import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! The native derived-category extension class vanishes exactly for split
short exact sequences. This statement does not assume enough projectives. -/
noncomputable section
namespace BGG
open CategoryTheory CategoryTheory.Abelian
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

theorem extClass_eq_zero_of_section {S : ShortComplex C} (hS : S.ShortExact)
    (s : S.X₃ ⟶ S.X₂) (hs : s ≫ S.g = 𝟙 S.X₃) :
    hS.extClass = 0 := by
  have h := congrArg (fun e : Ext S.X₂ S.X₁ 1 =>
    (Ext.mk₀ s).comp e (zero_add 1)) hS.comp_extClass
  simpa only [Ext.mk₀_comp_mk₀_assoc, hs, Ext.mk₀_id_comp, Ext.comp_zero] using h

theorem extClass_eq_zero_iff_section {S : ShortComplex C} (hS : S.ShortExact) :
    hS.extClass = 0 ↔ ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS
      (Ext.mk₀ (𝟙 S.X₃)) (rfl : 0 + 1 = 1) (by simp [hz])
    obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective S.X₃ S.X₂).2 x
    exact ⟨s, (Ext.mk₀_bijective S.X₃ S.X₃).1 (by
      simpa only [Ext.mk₀_comp_mk₀] using hx)⟩
  · rintro ⟨s, hs⟩
    exact extClass_eq_zero_of_section hS s hs

theorem extClass_eq_zero_iff_splitting {S : ShortComplex C} (hS : S.ShortExact) :
    hS.extClass = 0 ↔ Nonempty S.Splitting := by
  rw [extClass_eq_zero_iff_section hS]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact s hs hS.mono_f⟩
  · rintro ⟨s⟩
    exact ⟨s.s, s.s_g⟩

end BGG
