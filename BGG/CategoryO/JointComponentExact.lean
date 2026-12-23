import BGG.CategoryO.JointComponentMaps
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-! Natural split summands of the identity preserve limits and colimits. -/

noncomputable section

namespace BGG.JointComponentExact

open CategoryTheory CategoryTheory.Limits

universe u v w z

section Split

variable {C : Type u} [Category.{v} C] (F : C ⥤ C)

/-- Compose the lifted cone with the projection to obtain the universal map. -/
theorem split_preservesLimits (i : F ⟶ 𝟭 C) (p : 𝟭 C ⟶ F) (h : i ≫ p = 𝟙 F) : PreservesLimitsOfSize.{z,w} F where
  preservesLimitsOfShape := ⟨fun {D} => ⟨fun {c} hc => by
    have split (X : C) : i.app X ≫ p.app X = 𝟙 (F.obj X) :=
      congrArg (fun a : F ⟶ F => a.app X) h
    let enlarge (s : Cone (D ⋙ F)) : Cone D :=
      (Cone.postcompose (Functor.whiskerLeft D i ≫ D.rightUnitor.hom)).obj s
    refine ⟨{ lift := fun s => hc.lift (enlarge s) ≫ p.app c.pt
              fac := ?_
              uniq := ?_ }⟩
    · intro s j
      change (hc.lift (enlarge s) ≫ p.app c.pt) ≫ F.map (c.π.app j) = s.π.app j
      have hn : p.app c.pt ≫ F.map (c.π.app j) = c.π.app j ≫ p.app (D.obj j) :=
        (p.naturality (c.π.app j)).symm
      rw [Category.assoc, hn, ← Category.assoc, hc.fac]
      change (s.π.app j ≫ i.app (D.obj j) ≫ 𝟙 _) ≫ p.app (D.obj j) = s.π.app j
      simp [Category.assoc, split]
    · intro s m hm
      have he : m ≫ i.app c.pt = hc.lift (enlarge s) := hc.uniq (enlarge s) _ (fun j => by
        have hn : i.app c.pt ≫ c.π.app j = F.map (c.π.app j) ≫ i.app (D.obj j) :=
          (i.naturality (c.π.app j)).symm
        rw [Category.assoc, hn, ← Category.assoc]
        change (m ≫ (F.mapCone c).π.app j) ≫ i.app (D.obj j) = s.π.app j ≫ (i.app (D.obj j) ≫ 𝟙 _)
        rw [hm j, Category.comp_id])
      rw [← he, Category.assoc, split] 
      exact (Category.comp_id m).symm⟩⟩

/-- Dually, precompose the universal descender with the inclusion of the summand. -/
theorem split_preservesColimits (i : F ⟶ 𝟭 C) (p : 𝟭 C ⟶ F) (h : i ≫ p = 𝟙 F) : PreservesColimitsOfSize.{z,w} F where
  preservesColimitsOfShape := ⟨fun {D} => ⟨fun {c} hc => by
    have split (X : C) : i.app X ≫ p.app X = 𝟙 (F.obj X) :=
      congrArg (fun a : F ⟶ F => a.app X) h
    let enlarge (s : Cocone (D ⋙ F)) : Cocone D :=
      (Cocone.precompose (D.rightUnitor.inv ≫ Functor.whiskerLeft D p)).obj s
    refine ⟨{ desc := fun s => i.app c.pt ≫ hc.desc (enlarge s)
              fac := ?_
              uniq := ?_ }⟩
    · intro s j
      change F.map (c.ι.app j) ≫ i.app c.pt ≫ hc.desc (enlarge s) = s.ι.app j
      have hn : F.map (c.ι.app j) ≫ i.app c.pt = i.app (D.obj j) ≫ c.ι.app j :=
        i.naturality (c.ι.app j)
      rw [← Category.assoc, hn, Category.assoc, hc.fac]
      change i.app (D.obj j) ≫ (𝟙 _ ≫ p.app (D.obj j)) ≫ s.ι.app j = s.ι.app j
      simp [← Category.assoc, split]
    · intro s m hm
      have he : p.app c.pt ≫ m = hc.desc (enlarge s) := hc.uniq (enlarge s) _ (fun j => by
        have hn : c.ι.app j ≫ p.app c.pt = p.app (D.obj j) ≫ F.map (c.ι.app j) :=
          p.naturality (c.ι.app j)
        rw [← Category.assoc, hn, Category.assoc]
        change p.app (D.obj j) ≫ (F.mapCocone c).ι.app j ≫ m = (𝟙 _ ≫ p.app (D.obj j)) ≫ s.ι.app j
        rw [hm j, Category.id_comp])
      rw [← he, ← Category.assoc, split] 
      exact (Category.id_comp m).symm⟩⟩

end Split

open LieAlgebra.IsKilling BGG.Lie.RootTriangular JointComponentMaps

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
  (label : RootCoset H × (Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K))

/-- Joint-component projection preserves limits of category O. -/
instance preservesLimits : PreservesLimitsOfSize.{z,w} (componentFunctor H Δ label) :=
  split_preservesLimits _ (componentInclusion H Δ label) (componentProjection H Δ label)
    (componentInclusion_projection H Δ label)

/-- Joint-component projection preserves colimits of category O. -/
instance preservesColimits : PreservesColimitsOfSize.{z,w} (componentFunctor H Δ label) :=
  split_preservesColimits _ (componentInclusion H Δ label) (componentProjection H Δ label)
    (componentInclusion_projection H Δ label)

end BGG.JointComponentExact