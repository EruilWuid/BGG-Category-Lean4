import BGG.CategoryO.TwoWeightModules
import BGG.CategoryO.Projective
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! Two projective covers and their duals suffice for the indecomposable classification in §3.12. -/
set_option Elab.async false
noncomputable section
namespace BGG.TwoWeight
open CategoryTheory Module
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {H N : LieSubalgebra K L} [LieRing.IsNilpotent H]
local notation "U" => UniversalEnvelopingAlgebra K L
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- A pair of uniserial covers with the second projective-injective and
the intermediate quotient of that cover injective. -/
structure Diagram (S T A B D : CategoryO.{u,u,u} K L H N) where
  left : A ⟶ S
  right : B ⟶ T
  inc : A ⟶ B
  drop : B ⟶ D
  surj_left : Function.Surjective left.hom.hom
  surj_right : Function.Surjective right.hom.hom
  mono_inc : Function.Injective inc.hom.hom
  surj_drop : Function.Surjective drop.hom.hom
  exact : right.hom.hom.ker = inc.hom.hom.range
  atom : IsAtom left.hom.hom.ker
  max_left : ∀ Z : Submodule U A.obj, Z ≠ ⊤ → Z ≤ left.hom.hom.ker
  max_right : ∀ Z : Submodule U B.obj, Z ≠ ⊤ → Z ≤ inc.hom.hom.range
  drop_ker : drop.hom.hom.ker ≠ ⊥
  drop_lt : drop.hom.hom.ker < inc.hom.hom.range
  small_projective : Projective A
  big_projective : Projective B
  big_injective : Injective B
  dual_injective : Injective D

variable {X S T A B D : CategoryO.{u,u,u} K L H N}

theorem iso_of_equiv (h : Nonempty (X.obj ≃ₗ[U] A.obj)) : Nonempty (X ≅ A) := by
  obtain ⟨e⟩ := h
  exact ⟨ObjectProperty.isoMk _ e.toModuleIso⟩

theorem iso_of_injective_submodule [Nontrivial A.obj] (hA : Injective A)
    (hX : ModuleIndecomposable U X.obj) (g : A.obj →ₗ[U] X.obj) (hg : Function.Injective g) :
    Nonempty (X ≅ A) := by
  let a : A ⟶ X := ObjectProperty.homMk (ModuleCat.ofHom g)
  let : Mono a := (categoryO_mono_iff_injective H N a).mpr hg
  obtain ⟨r,hr⟩ := Injective.factors (𝟙 A) a
  exact iso_of_equiv (equiv_of_retract hX g r.hom.hom
    (fun x => congrArg (fun f : A ⟶ A => f.hom.hom x) hr))

theorem section_of_projective (hB : Projective B)
    (t : X.obj →ₗ[U] B.obj) (ht : Function.Surjective t) :
    ∃ l : B.obj →ₗ[U] X.obj, ∀ y, t (l y) = y := by
  let a : X ⟶ B := ObjectProperty.homMk (ModuleCat.ofHom t)
  let : Epi a := (categoryO_epi_iff_surjective H N a).mpr ht
  obtain ⟨l,hl⟩ := Projective.factors (𝟙 B) a
  exact ⟨l.hom.hom,fun y => congrArg (fun f : B ⟶ B => f.hom.hom y) hl⟩

theorem Diagram.small_head [Nontrivial S.obj] [Nontrivial A.obj] [Nontrivial B.obj]
    (d : Diagram S T A B D) (hX : ModuleIndecomposable U X.obj)
    (f : X ⟶ S) (hf : Function.Surjective f.hom.hom) :
    Nonempty (X ≅ S) ∨ Nonempty (X ≅ A) ∨ Nonempty (X ≅ B) := by
  let : Epi f := (categoryO_epi_iff_surjective H N f).mpr hf
  let := d.small_projective
  let := d.big_injective
  obtain ⟨g,hg⟩ := Projective.factors d.left f
  rcases small_lift hX d.left.hom.hom d.surj_left d.atom f.hom.hom g.hom.hom
      (fun x => congrArg (fun u : A ⟶ S => u.hom.hom x) hg) with he|hi
  · exact Or.inl (iso_of_equiv he)
  let : Mono g := (categoryO_mono_iff_injective H N g).mpr hi
  obtain ⟨j,hj⟩ := Injective.factors d.inc g
  right
  exact (equiv_of_small_mono hX d.inc.hom.hom d.mono_inc d.max_right g.hom.hom j.hom.hom
    (fun x => congrArg (fun u : A ⟶ B => u.hom.hom x) hj)
    (section_of_projective (X := X) d.big_projective)).imp iso_of_equiv iso_of_equiv

theorem Diagram.large_head [Nontrivial T.obj] [Nontrivial B.obj] [Nontrivial D.obj]
    (d : Diagram S T A B D) (hX : ModuleIndecomposable U X.obj)
    (f : X ⟶ T) (hf : Function.Surjective f.hom.hom) :
    Nonempty (X ≅ T) ∨ Nonempty (X ≅ B) ∨ Nonempty (X ≅ D) := by
  let : Epi f := (categoryO_epi_iff_surjective H N f).mpr hf
  let := d.big_projective
  obtain ⟨g,hg⟩ := Projective.factors d.right f
  rcases large_lift hX d.right.hom.hom d.surj_right d.inc.hom.hom d.exact
    _ d.atom d.max_left d.drop.hom.hom d.surj_drop d.drop_ker d.drop_lt
    f.hom.hom g.hom.hom (fun x => congrArg (fun u : B ⟶ T => u.hom.hom x) hg)
    with he|hi|⟨l,hl⟩
  · exact Or.inl (iso_of_equiv he)
  · exact Or.inr (Or.inl (iso_of_injective_submodule d.big_injective hX _ hi))
  · exact Or.inr (Or.inr (iso_of_injective_submodule d.dual_injective hX _ hl))

/-- The five possibilities for an indecomposable with one of the two simple quotients. -/
theorem Diagram.classify [Nontrivial S.obj] [Nontrivial T.obj] [Nontrivial A.obj]
    [Nontrivial B.obj] [Nontrivial D.obj] (d : Diagram S T A B D)
    (hX : ModuleIndecomposable U X.obj)
    (h : (∃ f : X ⟶ S, Function.Surjective f.hom.hom) ∨
         (∃ f : X ⟶ T, Function.Surjective f.hom.hom)) :
    Nonempty (X ≅ S) ∨ Nonempty (X ≅ T) ∨ Nonempty (X ≅ A) ∨
      Nonempty (X ≅ D) ∨ Nonempty (X ≅ B) := by
  rcases h with ⟨f,hf⟩ | ⟨f,hf⟩
  · rcases d.small_head hX f hf with e|e|e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
  · rcases d.large_head hX f hf with e|e|e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))

end BGG.TwoWeight
