import BGG.CategoryO.ExtSplitting
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-! Pushout extensions and the actual native Ext-one vanishing criterion. -/
noncomputable section
namespace BGG
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Change the kernel of an actual short complex by a pushout. -/
@[reducible] def pushoutExtension (S : ShortComplex C) {Y : C} (a : S.X₁ ⟶ Y) :
    ShortComplex C :=
  ShortComplex.mk (pushout.inr S.f a)
    (pushout.desc S.g 0 (by simp only [S.zero, comp_zero]))
    (by simp)

def pushoutExtensionMap (S : ShortComplex C) {Y : C} (a : S.X₁ ⟶ Y) :
    S ⟶ pushoutExtension S a where
  τ₁ := a
  τ₂ := pushout.inl S.f a
  τ₃ := 𝟙 S.X₃
  comm₁₂ := pushout.condition.symm
  comm₂₃ := by simp [pushoutExtension]

/-- Pushout of a short exact sequence is again short exact, with the same quotient. -/
theorem pushoutExtension_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    {Y : C} (a : S.X₁ ⟶ Y) : (pushoutExtension S a).ShortExact := by
  let T := pushoutExtension S a
  letI := hS.mono_f
  letI := hS.epi_g
  have hfac : pushout.inl S.f a ≫ T.g = S.g := by simp [T, pushoutExtension]
  haveI : Epi (pushout.inl S.f a ≫ T.g) := by rw [hfac]; exact hS.epi_g
  haveI : Epi T.g := epi_of_epi (pushout.inl S.f a) T.g
  haveI : Mono T.f := by change Mono (pushout.inr S.f a); infer_instance
  have hc : IsColimit (CokernelCofork.ofπ T.g T.zero) := by
    apply CokernelCofork.IsColimit.ofπ'
    intro Z q hq
    change pushout S.f a ⟶ Z at q
    change pushout.inr S.f a ≫ q = 0 at hq
    have hq' : S.f ≫ (pushout.inl S.f a ≫ q) = 0 := by
      rw [← Category.assoc, pushout.condition, Category.assoc]
      change a ≫ T.f ≫ q = 0
      rw [hq, comp_zero]
    obtain ⟨r, hr⟩ := CokernelCofork.IsColimit.desc' hS.gIsCokernel
      (pushout.inl S.f a ≫ q) hq'
    refine ⟨r, ?_⟩
    · apply pushout.hom_ext
      · simpa [T, pushoutExtension] using hr
      · simpa [T, pushoutExtension] using hq.symm
  exact { exact := T.exact_of_g_is_cokernel hc
          mono_f := inferInstance
          epi_g := epi_of_isColimit_cofork hc }

/-- In a category with enough projectives, splitting of every actual extension
implies vanishing of the whole native Ext-one group. -/
theorem ext1_subsingleton_of_split_extensions [HasExt.{w} C] [EnoughProjectives C]
    (X Y : C)
    (hsplit : ∀ (S : ShortComplex C) (hS : S.ShortExact)
      (e₁ : Y ≅ S.X₁) (e₃ : S.X₃ ≅ X), Nonempty S.Splitting) :
    Subsingleton (Ext X Y 1) := by
  apply subsingleton_of_forall_eq 0
  intro e
  let S := ShortComplex.mk (kernel.ι (Projective.π X)) (Projective.π X)
    (kernel.condition (Projective.π X))
  have hS : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel S.g) }
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ hS Y e
    (Ext.eq_zero_of_projective _) (add_zero 1)
  obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective S.X₁ Y).2 z
  let T := pushoutExtension S a
  have hT : T.ShortExact := pushoutExtension_shortExact hS a
  have hzero : hT.extClass = 0 :=
    (extClass_eq_zero_iff_splitting hT).mpr (hsplit T hT (Iso.refl Y) (Iso.refl X))
  have hn := hS.extClass_naturality hT (pushoutExtensionMap S a)
  have hza : hS.extClass.comp (Ext.mk₀ a) (add_zero 1) = 0 := by
    simpa only [pushoutExtensionMap, Ext.mk₀_id_comp, hzero] using hn
  exact hz.symm.trans hza
/-- The long exact sequence gives a useful Ext-one vanishing criterion. -/
theorem ext1_subsingleton_of_kernel_hom_zero [HasExt.{w} C]
    {S : ShortComplex C} (hS : S.ShortExact) (Y : C)
    (hHom : ∀ f : S.X₁ ⟶ Y, f = 0)
    (hExt : Subsingleton (Ext S.X₂ Y 1)) : Subsingleton (Ext S.X₃ Y 1) := by
  letI := hExt
  apply subsingleton_of_forall_eq 0
  intro e
  obtain ⟨z,hz⟩ := Ext.contravariant_sequence_exact₃ hS Y e
    (Subsingleton.elim _ _) (add_zero 1)
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective S.X₁ Y).2 z
  rw [hHom f, Ext.mk₀_zero, Ext.comp_zero] at hz
  exact hz.symm
end BGG





