import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-! Comparison of Ext under an exact functor and a fixed map of the source objects. -/

noncomputable section

namespace BGG.ExtRestrictionComparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u u' v v' w w'

variable (K : Type*) [Field K]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear K C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear K D] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [Functor.Linear K F] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X : C} {Y : D} (j : Y ⟶ F.obj X)

set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

/-- Apply the exact functor to an extension and precompose with the fixed degree-zero source map. -/
def comparison (Z : C) (n : ℕ) : Ext X Z n →ₗ[K] Ext Y (F.obj Z) n :=
  ((Ext.mk₀ j).precompOfLinear K (F.obj Z) (zero_add n)).comp (F.mapExtLinearMap K X Z n)

@[simp] theorem comparison_mk₀ {Z : C} (f : X ⟶ Z) :
    comparison K F j Z 0 (Ext.mk₀ f) = Ext.mk₀ (j ≫ F.map f) := by
  simp only [comparison,LinearMap.comp_apply,Functor.mapExtLinearMap_apply,
    Ext.mapExactFunctor_mk₀,Ext.bilinearCompOfLinear_apply_apply,Ext.mk₀_comp_mk₀]

/-- Comparison commutes with Yoneda composition in the second argument. -/
theorem comparison_comp {A B : C} {n m p : ℕ} (a : Ext X A n) (b : Ext A B m) (h : n+m=p) :
    comparison K F j B p (a.comp b h) =
      (comparison K F j A n a).comp (b.mapExactFunctor F) h := by
  simp only [comparison,LinearMap.comp_apply,Functor.mapExtLinearMap_apply,
    Ext.mapExactFunctor_comp,Ext.bilinearCompOfLinear_apply_apply]
  simpa only [zero_add] using
    (Ext.comp_assoc (Ext.mk₀ j) (a.mapExactFunctor F) (b.mapExactFunctor F) (zero_add n)
      h (by simpa only [zero_add] using h)).symm

/-- If ordinary Hom comparison is bijective and target positive Ext vanishes on the
images of source injectives, the higher comparison maps are bijective. -/
theorem comparison_bijective [EnoughInjectives C]
    (hz : ∀ Z : C, Function.Bijective (fun f : X ⟶ Z => j ≫ F.map f))
    (hi : ∀ I : C, Injective I → ∀ n : ℕ, Subsingleton (Ext Y (F.obj I) (n+1)))
    (n : ℕ) (Z : C) : Function.Bijective (comparison K F j Z n) := by
  induction n generalizing Z with
  | zero =>
    constructor
    · intro a b h
      obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective X Z).surjective a
      obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective X Z).surjective b
      rw [comparison_mk₀,comparison_mk₀] at h
      exact congrArg Ext.mk₀ ((hz Z).injective ((Ext.mk₀_bijective Y (F.obj Z)).injective h))
    · intro a
      obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective Y (F.obj Z)).surjective a
      obtain ⟨f,hf⟩ := (hz Z).surjective g
      change j ≫ F.map f = g at hf
      exact ⟨Ext.mk₀ f,by rw [comparison_mk₀,hf]⟩
  | succ n ih =>
    let I : InjectivePresentation Z := Classical.arbitrary _
    let S := ShortComplex.mk I.f (cokernel.π I.f) (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have hSF := hS.map F
    letI : Injective S.X₂ := I.injective
    letI : Subsingleton (Ext X S.X₂ (n+1)) := Ext.subsingleton_of_injective _ _ n
    letI : Subsingleton (Ext Y (S.map F).X₂ (n+1)) := hi I.J I.injective n
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (comparison K F j S.X₂ n).toAddMonoidHom
      (comparison K F j S.X₃ n).toAddMonoidHom
      (comparison K F j S.X₁ (n+1)).toAddMonoidHom
      (by
        ext a
        symm
        exact (comparison_comp K F j a (Ext.mk₀ S.g) (add_zero n)).trans
          (by rw [Ext.mapExactFunctor_mk₀] <;> rfl))
      (by
        ext a
        symm
        exact (comparison_comp K F j a hS.extClass rfl).trans
          (by rw [Ext.mapExactFunctor_extClass] <;> rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' X hS n (n+1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' Y hSF n (n+1) rfl))
      (ih _).surjective (ih _)
      (fun a => Ext.covariant_sequence_exact₁ _ hS a (by subsingleton) rfl)
      (fun a => Ext.covariant_sequence_exact₁ _ hSF a (by subsingleton) rfl)

/-- The induced isomorphism is linear over the base field. -/
def comparisonEquiv [EnoughInjectives C]
    (hz : ∀ Z : C, Function.Bijective (fun f : X ⟶ Z => j ≫ F.map f))
    (hi : ∀ I : C, Injective I → ∀ n : ℕ, Subsingleton (Ext Y (F.obj I) (n+1)))
    (n : ℕ) (Z : C) : Ext X Z n ≃ₗ[K] Ext Y (F.obj Z) n :=
  LinearEquiv.ofBijective (comparison K F j Z n) (comparison_bijective K F j hz hi n Z)

end BGG.ExtRestrictionComparison