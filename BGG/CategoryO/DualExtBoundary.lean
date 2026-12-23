import BGG.CategoryO.ExtHomBoundary
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.LinearAlgebra.Isomorphisms

/-! Presentations of first Ext from either side of the pairing in §3.2(e). -/
set_option Elab.async false
noncomputable section
namespace BGG.DualExt
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
universe u v w
variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [Abelian C]
  [Linear K C] [HasExt.{w} C]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable (K) {S : ShortComplex C} (hS : S.ShortExact) (Y : C)

/-- The connecting map for the first variable. -/
def leftBoundary : (S.X₁ ⟶ Y) →ₗ[K] Ext S.X₃ Y 1 :=
  (hS.extClass.precompOfLinear K Y (add_zero 1)).comp
    (Ext.linearEquiv₀ (R:=K)).symm.toLinearMap

/-- The connecting map for the second variable. -/
def rightBoundary : (Y ⟶ S.X₃) →ₗ[K] Ext Y S.X₁ 1 :=
  (hS.extClass.postcompOfLinear K Y (zero_add 1)).comp
    (Ext.linearEquiv₀ (R:=K)).symm.toLinearMap

theorem left_surjective [Projective S.X₂] : Function.Surjective (leftBoundary K hS Y) := by
  intro x
  obtain ⟨z,hz⟩ := Ext.contravariant_sequence_exact₃ hS Y x (Ext.eq_zero_of_projective _) (add_zero 1)
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective S.X₁ Y).2 z
  exact ⟨f,hz⟩

theorem right_surjective [Injective S.X₂] : Function.Surjective (rightBoundary K hS Y) := by
  intro x
  let : Subsingleton (Ext Y S.X₂ 1) := Ext.subsingleton_of_injective Y S.X₂ 0
  obtain ⟨z,hz⟩ := Ext.covariant_sequence_exact₁ Y hS x (Subsingleton.elim _ _) (zero_add 1)
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective Y S.X₃).2 z
  exact ⟨f,hz⟩

theorem left_zero_iff (f : S.X₁ ⟶ Y) :
    leftBoundary K hS Y f = 0 ↔ ∃ g : S.X₂ ⟶ Y, S.f ≫ g = f := by
  change hS.extClass.comp (Ext.mk₀ f) (add_zero 1) = 0 ↔ _
  constructor
  · intro hz
    obtain ⟨z,hz⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ f) (add_zero 1) hz
    obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective S.X₂ Y).2 z
    exact ⟨g,(Ext.mk₀_bijective S.X₁ Y).1 (by simpa using hz)⟩
  · rintro ⟨g,rfl⟩
    simpa using (hS.extClass_comp_assoc (Ext.mk₀ g) (h := add_zero 1))

theorem right_zero_iff (f : Y ⟶ S.X₃) :
    rightBoundary K hS Y f = 0 ↔ ∃ g : Y ⟶ S.X₂, g ≫ S.g = f := by
  change (Ext.mk₀ f).comp hS.extClass (zero_add 1) = 0 ↔ _
  constructor
  · intro hz
    obtain ⟨z,hz⟩ := Ext.covariant_sequence_exact₃ Y hS (Ext.mk₀ f) (zero_add 1) hz
    obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective Y S.X₂).2 z
    exact ⟨g,(Ext.mk₀_bijective Y S.X₃).1 (by simpa using hz)⟩
  · rintro ⟨g,rfl⟩
    rw [← Ext.mk₀_comp_mk₀,Ext.comp_assoc_of_second_deg_zero,hS.comp_extClass,Ext.comp_zero]

section Comparison
variable {A B E : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup E] [Module K E]
variable (f : A →ₗ[K] B) (g : A →ₗ[K] E)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hker : ∀ x, f x = 0 ↔ g x = 0)

def boundaryEquiv : B ≃ₗ[K] E :=
  (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ (show f.ker = g.ker from SetLike.ext fun x => hker x)).trans
      (g.quotKerEquivOfSurjective hg))

theorem boundaryEquiv_apply (x : A) : boundaryEquiv K f g hf hg hker (f x) = g x := by
  let a := f.quotKerEquivOfSurjective hf
  change boundaryEquiv K f g hf hg hker (a (f.ker.mkQ x)) = g x
  rw [boundaryEquiv,LinearEquiv.trans_apply,show a = f.quotKerEquivOfSurjective hf from rfl,
    LinearEquiv.symm_apply_apply]
  rfl

end Comparison
end BGG.DualExt
