import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Grothendieck groups for full subcategories with the exact sequences
inherited from the ambient abelian category. -/
set_option Elab.async false
noncomputable section
namespace BGG.FullSubcategoryKZero
open CategoryTheory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

inductive Relation : (P.FullSubcategory →₀ ℤ) → Prop where
  | iso (X Y : P.FullSubcategory) (e : X.obj ≅ Y.obj) :
      Relation (Finsupp.single X 1 - Finsupp.single Y 1)
  | exact (X Y Z : P.FullSubcategory) (i : X.obj ⟶ Y.obj) (p : Y.obj ⟶ Z.obj)
      (hz : i ≫ p = 0) (hs : (ShortComplex.mk i p hz).ShortExact) :
      Relation (Finsupp.single Y 1 - Finsupp.single X 1 - Finsupp.single Z 1)

def relations : Submodule ℤ (P.FullSubcategory →₀ ℤ) :=
  Submodule.span ℤ {r | Relation P r}

abbrev Group := (P.FullSubcategory →₀ ℤ) ⧸ relations P

def cls (X : P.FullSubcategory) : Group P := (relations P).mkQ (Finsupp.single X 1)

theorem cls_iso (X Y : P.FullSubcategory) (e : X.obj ≅ Y.obj) : cls P X = cls P Y := by
  apply sub_eq_zero.mp
  rw [cls,cls,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Relation.iso X Y e))

theorem cls_exact (X Y Z : P.FullSubcategory) (i : X.obj ⟶ Y.obj) (p : Y.obj ⟶ Z.obj)
    (hz : i ≫ p = 0) (hs : (ShortComplex.mk i p hz).ShortExact) :
    cls P Y = cls P X + cls P Z := by
  apply sub_eq_zero.mp
  rw [← sub_sub,cls,cls,cls,← map_sub,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (Relation.exact X Y Z i p hz hs))

theorem ext {A : Type*} [AddCommGroup A] (f g : Group P →ₗ[ℤ] A)
    (h : ∀ X, f (cls P X) = g (cls P X)) : f = g := by
  have he : f.comp (relations P).mkQ = g.comp (relations P).mkQ := by
    apply Finsupp.lhom_ext
    intro X n
    have hn : Finsupp.single X n = n • Finsupp.single X (1:ℤ) := by simp
    rw [hn,map_smul,map_smul]
    exact congrArg (fun x => n • x) (h X)
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relations P).mkQ_surjective x
  exact LinearMap.congr_fun he v

variable {D : Type u'} [Category.{v'} D] [Abelian D] (Q : ObjectProperty D)
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (hF : ∀ X, P X → Q (F.obj X))

def induced (hF : ∀ X, P X → Q (F.obj X)) : Group P →ₗ[ℤ] Group Q := by
  let a := fun X : P.FullSubcategory => cls Q ⟨F.obj X.obj,hF X.obj X.property⟩
  let f := Finsupp.linearCombination ℤ a
  have hf (X : P.FullSubcategory) : f (Finsupp.single X 1) = a X := by simp [f]
  refine (relations P).liftQ f (Submodule.span_le.mpr ?_)
  intro r hr
  change f r = 0
  cases hr with
  | iso X Y e =>
    rw [map_sub,hf,hf,sub_eq_zero]
    exact cls_iso Q _ _ (F.mapIso e)
  | exact X Y Z i p hz hs =>
    rw [map_sub,map_sub,hf,hf,hf,sub_sub,sub_eq_zero]
    exact cls_exact Q _ _ _ (F.map i) (F.map p) ((ShortComplex.mk i p hz).map F).zero
      (hs.map_of_exact F)

@[simp] theorem induced_cls (X : P.FullSubcategory) :
    induced P Q F hF (cls P X) = cls Q ⟨F.obj X.obj,hF X.obj X.property⟩ := by
  simp [induced,cls]

variable (R : D ⥤ C) [R.PreservesZeroMorphisms] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  (hR : ∀ Y, Q Y → P (R.obj Y))

theorem induced_inverse (a : 𝟭 C ≅ F ⋙ R) :
    (induced Q P R hR).comp (induced P Q F hF) = LinearMap.id := by
  apply ext
  intro X
  rw [LinearMap.comp_apply,induced_cls,induced_cls,LinearMap.id_apply]
  exact cls_iso P _ _ (a.app X.obj).symm

def inducedEquiv (hF : ∀ X, P X → Q (F.obj X)) (hR : ∀ Y, Q Y → P (R.obj Y))
    (a : 𝟭 C ≅ F ⋙ R) (b : R ⋙ F ≅ 𝟭 D) : Group P ≃ₗ[ℤ] Group Q :=
  LinearEquiv.ofLinearMap (induced P Q F hF) (induced Q P R hR)
    (induced_inverse Q P R hR F hF b.symm)
    (induced_inverse P Q F hF R hR a)

theorem inducedEquiv_cls (a : 𝟭 C ≅ F ⋙ R) (b : R ⋙ F ≅ 𝟭 D) (X : P.FullSubcategory) :
    inducedEquiv P Q F R hF hR a b (cls P X) =
      cls Q ⟨F.obj X.obj,hF X.obj X.property⟩ :=
  induced_cls P Q F hF X

end BGG.FullSubcategoryKZero
