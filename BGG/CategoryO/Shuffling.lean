import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! The shuffling functor of §7.15, defined as the pointwise cokernel of
the unit of an adjunction. The construction is natural in the input object. -/
set_option Elab.async false
noncomputable section
namespace BGG.Shuffling
open CategoryTheory CategoryTheory.Limits
universe u v w z
variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{z} D]
  [Abelian C] [Abelian D] {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G)
set_option backward.isDefEq.respectTransparency false

def functor : C ⥤ C where
  obj X := cokernel (a.unit.app X)
  map {X Y} f := cokernel.map _ _ f (G.map (F.map f)) (a.unit.naturality f).symm
  map_id X := by
    apply (cancel_epi (cokernel.π (a.unit.app X))).mp
    simp only [cokernel.map,cokernel.π_desc,Category.comp_id]
    rw [F.map_id,G.map_id]
    exact Category.id_comp (cokernel.π (a.unit.app X))
  map_comp {X Y Z} f g := by
    apply (cancel_epi (cokernel.π (a.unit.app X))).mp
    simp only [cokernel.map,cokernel.π_desc,cokernel.π_desc_assoc,Functor.map_comp,Category.assoc]

def projection : F ⋙ G ⟶ functor a where
  app X := cokernel.π (a.unit.app X)
  naturality _ _ _ := (cokernel.π_desc _ _ _).symm

omit [Abelian D] in
theorem condition (X : C) : a.unit.app X ≫ (projection a).app X = 0 :=
  cokernel.condition _

instance projection_epi (X : C) : Epi ((projection a).app X) :=
  inferInstanceAs (Epi (cokernel.π (a.unit.app X)))

def desc {X Y : C} (p : G.obj (F.obj X) ⟶ Y) (hp : a.unit.app X ≫ p = 0) :
    (functor a).obj X ⟶ Y := cokernel.desc _ p hp

omit [Abelian D] in
theorem projection_desc {X Y : C} (p : G.obj (F.obj X) ⟶ Y) (hp : a.unit.app X ≫ p = 0) :
    (projection a).app X ≫ desc a p hp = p := cokernel.π_desc _ _ _

omit [Abelian D] in
theorem desc_unique {X Y : C} (p : G.obj (F.obj X) ⟶ Y) (hp : a.unit.app X ≫ p = 0)
    (q : (functor a).obj X ⟶ Y) (hq : (projection a).app X ≫ q = p) :
    q = desc a p hp := by
  apply (cancel_epi ((projection a).app X)).mp
  rw [hq,projection_desc]

theorem unit_zero_iff [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (X : C) :
    a.unit.app X = 0 ↔ IsZero (F.obj X) := by
  constructor
  · intro he
    apply (IsZero.iff_id_eq_zero _).mpr
    have h := a.left_triangle_components X
    rw [he,F.map_zero,zero_comp] at h
    exact h.symm
  · exact fun hz => (G.map_isZero hz).eq_of_tgt _ _

theorem vanishes_of_killed [G.PreservesZeroMorphisms] {X : C} (h : IsZero (F.obj X)) :
    IsZero ((functor a).obj X) :=
  IsZero.of_epi ((projection a).app X) (G.map_isZero h)

end BGG.Shuffling
