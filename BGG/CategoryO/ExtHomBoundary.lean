import BGG.CategoryO.ExtYoneda
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-! Linear boundary isomorphisms for an actual short exact sequence. -/
noncomputable section
namespace BGG
open CategoryTheory CategoryTheory.Abelian
universe u v w t
variable {R : Type t} [CommRing R] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear R C] [HasExt.{w} C]

/-- If the middle Hom and Ext-one groups vanish, the actual connecting map
identifies kernel Hom with quotient Ext-one, over the scalar field/ring. -/
def homKernelExt1Equiv {S : ShortComplex C} (hS : S.ShortExact) (Y : C)
    (hHom : ∀ f : S.X₂ ⟶ Y, f = 0) (hExt : Subsingleton (Ext S.X₂ Y 1)) :
    (S.X₁ ⟶ Y) ≃ₗ[R] Ext S.X₃ Y 1 := by
  let F : (S.X₁ ⟶ Y) →ₗ[R] Ext S.X₃ Y 1 :=
    (Ext.precompOfLinear hS.extClass R Y (add_zero 1)).comp
      (Ext.linearEquiv₀ (R:=R)).symm.toLinearMap
  have hzero : ∀ f : S.X₁ ⟶ Y, F f = 0 → f = 0 := by
    intro f hf
    change hS.extClass.comp (Ext.mk₀ f) (add_zero 1) = 0 at hf
    obtain ⟨z,hz⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ f) (add_zero 1) hf
    obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective S.X₂ Y).2 z
    rw [hHom g, Ext.mk₀_zero, Ext.comp_zero] at hz
    apply (Ext.mk₀_bijective S.X₁ Y).1
    exact hz.symm.trans (Ext.mk₀_zero _ _).symm
  have hinj : Function.Injective F := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hab, sub_self]
  have hsurj : Function.Surjective F := by
    letI := hExt
    intro e
    obtain ⟨z,hz⟩ := Ext.contravariant_sequence_exact₃ hS Y e
      (Subsingleton.elim _ _) (add_zero 1)
    obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective S.X₁ Y).2 z
    exact ⟨f,hz⟩
  exact LinearEquiv.ofBijective F ⟨hinj,hsurj⟩
end BGG
