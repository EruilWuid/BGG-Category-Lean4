import BGG.CategoryO.HighestWeightExt
import BGG.CategoryO.HomFiniteCategory
import BGG.CategoryO.ProjectiveEnough
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

noncomputable section
namespace BGG.StandardFiltration
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
universe u v w
variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [Abelian C]
  [Linear K C] [HasExt C]

/-- Relative Ext-one vanishing makes restriction on actual Hom spaces surjective. -/
theorem hom_restriction_surjective {S : ShortComplex C} (hS : S.ShortExact) (Y : C)
    [Subsingleton (Ext S.X₃ Y 1)] : Function.Surjective (Linear.leftComp K Y S.f) := by
  intro f
  obtain ⟨x,hx⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ f) (by decide : 1+0=1)
    (Subsingleton.elim _ 0)
  obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective S.X₂ Y).2 x
  refine ⟨g,(Ext.mk₀_bijective S.X₁ Y).1 ?_⟩
  change Ext.mk₀ (S.f ≫ g) = Ext.mk₀ f
  simpa only [Ext.mk₀_comp_mk₀] using hx

/-- Actual Hom dimensions add across a short exact sequence when the obstruction Ext vanishes. -/
theorem finrank_hom_of_ext_zero {S : ShortComplex C} (hS : S.ShortExact) (Y : C)
    [Subsingleton (Ext S.X₃ Y 1)] [Module.Finite K (S.X₂ ⟶ Y)] :
    Module.finrank K (S.X₂ ⟶ Y) =
      Module.finrank K (S.X₁ ⟶ Y) + Module.finrank K (S.X₃ ⟶ Y) := by
  letI : Epi S.g := hS.epi_g
  let f := Linear.leftComp K Y S.g
  let q := Linear.leftComp K Y S.f
  have hf : Function.Injective f := by
    intro a b hab
    exact (cancel_epi S.g).mp hab
  have hq := hom_restriction_surjective (K:=K) hS Y
  have hk : q.ker = f.range := by
    ext a
    change S.f ≫ a = 0 ↔ ∃ b, S.g ≫ b = a
    constructor
    · intro ha
      obtain ⟨b,hb⟩ := Ext.contravariant_sequence_exact₂ hS Y (Ext.mk₀ a)
        (by simp only [Ext.mk₀_comp_mk₀,ha,Ext.mk₀_zero])
      obtain ⟨b,rfl⟩ := (Ext.mk₀_bijective S.X₃ Y).2 b
      exact ⟨b,(Ext.mk₀_bijective S.X₂ Y).1 (by simpa only [Ext.mk₀_comp_mk₀] using hb)⟩
    · rintro ⟨b,rfl⟩
      simp only [← Category.assoc,S.zero,zero_comp]
  have hr : Module.finrank K q.range = Module.finrank K (S.X₁ ⟶ Y) :=
    (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hq)).finrank_eq
  have hn : Module.finrank K q.ker = Module.finrank K (S.X₃ ⟶ Y) := by
    rw [hk]
    exact (LinearEquiv.ofInjective f hf).finrank_eq.symm
  rw [← q.finrank_range_add_finrank_ker,hr,hn]
end BGG.StandardFiltration



