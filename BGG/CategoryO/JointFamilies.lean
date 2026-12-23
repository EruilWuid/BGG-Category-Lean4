import BGG.CategoryO.JointComponentMaps
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Equivalence

/-! The decomposition functor to finite-support families of actual joint blocks. -/

noncomputable section

namespace BGG.JointFamilies

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO JointComponentMaps
open scoped ModuleCat.Algebra Classical
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "Label" => RootCoset H × (Subalgebra.center K U →ₐ[K] K)
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- The component labeled by `p` fills an object that is supported entirely in that block. -/
def Pure (p : Label) (X : O) : Prop := Center.rootCentralComponent (M := X.obj) H p = ⊤

/-- The component functor lands in its specified pure block. -/
theorem component_pure (p : Label) (X : O) : Pure H Δ p ((componentFunctor H Δ p).obj X) := by
  let S := Center.rootCentralComponent (M := X.obj) H p
  apply top_unique
  intro x _
  have hx := preserves H (projection H Δ X.property p) p (x : S).val (x : S).property
  rw [projection_same H Δ X.property p (x : S)] at hx
  exact hx

/-- The component at the full label of a pure object is isomorphic to that object. -/
def componentPureIso (p : Label) (X : O) (hx : Pure H Δ p X) :
    (componentFunctor H Δ p).obj X ≅ X where
  hom := (componentInclusion H Δ p).app X
  inv := (componentProjection H Δ p).app X
  hom_inv_id := congrArg (fun a => a.app X) (componentInclusion_projection H Δ p)
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hmem : x ∈ Center.rootCentralComponent (M := X.obj) H p := by rw [hx]; trivial
    exact congrArg Subtype.val (projection_same H Δ X.property p ⟨x,hmem⟩)

private theorem component_isZero_of_bot (p : Label) (X : O)
    (hp : Center.rootCentralComponent (M := X.obj) H p = ⊥) :
    IsZero ((componentFunctor H Δ p).obj X) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let S := Center.rootCentralComponent (M := X.obj) H p
  have hx : (x : S).val = 0 := by
    have he : (x : S).val ∈ (⊥ : Submodule U X.obj) :=
      (congrArg (fun T : Submodule U X.obj => (x : S).val ∈ T) hp).mp (x : S).property
    simpa only [Submodule.mem_bot] using he
  exact Subtype.ext hx

/-- Other components of a pure object vanish. -/
theorem componentPure_other_isZero {p q : Label} (hne : q ≠ p) (X : O) (hp : Pure H Δ p X) :
    IsZero ((componentFunctor H Δ q).obj X) := by
  apply component_isZero_of_bot H Δ q X
  apply bot_unique
  intro x hx
  have hp' : x ∈ Center.rootCentralComponent (M := X.obj) H p := by rw [hp]; trivial
  have hy := (projection_same H Δ X.property p ⟨x, hp'⟩).symm.trans
    (projection_other H Δ X.property hne ⟨x, hx⟩)
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val hy

/-- The objects in the product category that are pure at each label and have finite support. -/
def familyProperty : ObjectProperty (Label → O) := fun F =>
  (∀ p, Pure H Δ p (F p)) ∧ {p | ¬ IsZero (F p)}.Finite

abbrev Family := (familyProperty H Δ).FullSubcategory

/-- Send an object to the family of its actual joint components. -/
def decompose : O ⥤ Family H Δ :=
  (familyProperty H Δ).lift (Functor.pi' (fun p : Label => componentFunctor H Δ p)) (fun X => by
    refine ⟨fun p => component_pure H Δ p X, ?_⟩
    apply (Center.rootCentralComponent_finite_decomposition H Δ X.property).2.1.subset
    intro p hp hbot
    exact hp (component_isZero_of_bot H Δ p X hbot))

/-- Every componentwise morphism uniquely glues to a morphism of the ambient objects. -/
def fullyFaithful : (decompose H Δ).FullyFaithful where
  preimage {X Y} f := ObjectProperty.homMk (ModuleCat.ofHom
    ((JointComponentMaps.homEquiv H Δ X.property).symm (fun p => (f.hom p).hom.hom)))
  map_preimage {X Y} f := by
    apply ObjectProperty.hom_ext
    funext p
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact congrFun ((JointComponentMaps.homEquiv H Δ X.property).apply_symm_apply
      (fun q => (f.hom q).hom.hom)) p
  preimage_map {X Y} f := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact (JointComponentMaps.homEquiv H Δ X.property).symm_apply_apply f.hom.hom

private def biproductIsoSingle {J : Type} [Fintype J] (A : J → O) (i : J)
    (hz : ∀ j, j ≠ i → IsZero (A j)) : (⨁ A) ≅ A i where
  hom := biproduct.π A i
  inv := biproduct.ι A i
  hom_inv_id := by
    apply biproduct.hom_ext
    intro j
    by_cases h : j = i
    · subst j
      simp
    · exact (hz j h).eq_of_tgt _ _
  inv_hom_id := by simp

private theorem biproductIsZero {J : Type} [Fintype J] (A : J → O) (hz : ∀ j, IsZero (A j)) :
    IsZero (⨁ A) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply biproduct.hom_ext
  intro j
  exact (hz j).eq_of_tgt _ _

/-- The finite direct sum of a family realizes it as the collection of components of an object. -/
theorem essSurj : (decompose H Δ).EssSurj where
  mem_essImage F := by
    classical
    let S : Set Label := {p | ¬ IsZero (F.obj p)}
    letI : Fintype S := F.property.2.fintype
    let J := Fin (Fintype.card S)
    let index : J ≃ S := (Fintype.equivFin S).symm
    let A : J → O := fun s => F.obj (index s).val
    refine ⟨⨁ A, ⟨ObjectProperty.isoMk (familyProperty H Δ) (Pi.isoMk (fun p => ?_))⟩⟩
    change (componentFunctor H Δ p).obj (⨁ A) ≅ F.obj p
    let B : J → O := (componentFunctor H Δ p).obj ∘ A
    refine (Functor.mapBiproduct (componentFunctor H Δ p) A) ≪≫ ?_
    change (⨁ B) ≅ F.obj p
    by_cases hp : p ∈ S
    · let i := index.symm ⟨p,hp⟩
      have hi : (index i).val = p := congrArg Subtype.val (index.apply_symm_apply ⟨p,hp⟩)
      have hz (j : J) (hj : j ≠ i) : IsZero (B j) :=
        componentPure_other_isZero H Δ
          (fun e : p = (index j).val => hj (index.injective (Subtype.ext (e.symm.trans hi.symm))))
          (F.obj (index j).val) (F.property.1 (index j).val)
      have he : B i = (componentFunctor H Δ p).obj (F.obj p) := by
        change (componentFunctor H Δ p).obj (F.obj (index i).val) = _
        rw [hi]
      exact biproductIsoSingle H Δ B i hz ≪≫ eqToIso he ≪≫
        componentPureIso H Δ p (F.obj p) (F.property.1 p)
    · have hz (j : J) : IsZero (B j) :=
        componentPure_other_isZero H Δ
          (fun e : p = (index j).val => hp (e.symm ▸ (index j).property))
          (F.obj (index j).val) (F.property.1 (index j).val)
      have hpz : IsZero (F.obj p) := by by_contra hn; exact hp hn
      exact (biproductIsZero H Δ B hz).iso hpz

/-- Category O is equivalent to the category of finite-support families of the joint blocks. -/
def equivalence : O ≌ Family H Δ := by
  letI : (decompose H Δ).IsEquivalence :=
    ⟨(fullyFaithful H Δ).faithful, (fullyFaithful H Δ).full, essSurj H Δ⟩
  exact (decompose H Δ).asEquivalence

end BGG.JointFamilies
