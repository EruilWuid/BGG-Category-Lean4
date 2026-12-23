import BGG.Center.RootCosetCompatibility
import BGG.CategoryO.CentralProjectionExact
import BGG.CategoryO.CentralBlock
import BGG.CategoryO.NativeVermaExtensions
import Mathlib.CategoryTheory.Abelian.ShortExact

/-! Morphisms of category O are componentwise for the joint block decomposition. -/
noncomputable section
namespace BGG.JointComponentMaps
open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical DirectSum ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
variable {M N : Type u}
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N] [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]
set_option maxHeartbeats 2500000

/-- An enveloping-linear map sends every joint component into the component with the same label. -/
theorem preserves (f : M →ₗ[U] N) (p : RootCoset H × (Subalgebra.center K U →ₐ[K] K))
    (x : M) (hx : x ∈ Center.rootCentralComponent (M := M) H p) :
    f x ∈ Center.rootCentralComponent (M := N) H p := by
  obtain ⟨hq,hχ⟩ := hx
  refine ⟨?_, CentralProjectionExact.preserves f p.2 x hχ⟩
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := N)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := N)
  let f' := envelopingLinearMapToLie f
  exact rootCosetWeightSpace_map_le H f' p.1 (Submodule.mem_map_of_mem hq)

/-- Restriction of an actual morphism to one joint component. -/
def restrict (f : M →ₗ[U] N) (p : RootCoset H × (Subalgebra.center K U →ₐ[K] K)) :
    Center.rootCentralComponent (M := M) H p →ₗ[U] Center.rootCentralComponent (M := N) H p :=
  (f.comp (Center.rootCentralComponent (M := M) H p).subtype).codRestrict _
    (fun x => preserves H f p x.val x.property)

private theorem internal (hM : IsInCategoryO K L H (nPos H Δ) M) :
    DirectSum.IsInternal (Center.rootCentralComponent (M := M) H) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Center.rootCentralComponent_independent H) (Center.rootCentralComponent_iSup_eq_top H Δ hM)

/-- The morphism set is exactly the product of the morphism sets on matching joint components. -/
def homEquiv (hM : IsInCategoryO K L H (nPos H Δ) M) :
    (M →ₗ[U] N) ≃ (∀ p : RootCoset H × (Subalgebra.center K U →ₐ[K] K),
      Center.rootCentralComponent (M := M) H p →ₗ[U] Center.rootCentralComponent (M := N) H p) := by
  classical
  let P := RootCoset H × (Subalgebra.center K U →ₐ[K] K)
  let A := Center.rootCentralComponent (M := M) H
  let B := Center.rootCentralComponent (M := N) H
  have hA : DirectSum.IsInternal A := internal H Δ hM
  let e : (⨁ p : P, A p) ≃ₗ[U] M := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA
  have hlof (p : P) (x : A p) : e (DirectSum.lof U P (fun q => A q) p x) = x.val :=
    DirectSum.coeLinearMap_lof A p x
  refine Equiv.ofBijective (fun f p => restrict H f p) ⟨?_,?_⟩
  · intro f g h
    have hcomp : f.comp e.toLinearMap = g.comp e.toLinearMap := by
      apply DirectSum.linearMap_ext
      intro p
      ext x
      change f (e (DirectSum.lof U P (fun q => A q) p x)) =
        g (e (DirectSum.lof U P (fun q => A q) p x))
      rw [hlof]
      exact congrArg Subtype.val (DFunLike.congr_fun (congrFun h p) x)
    ext m
    obtain ⟨x,rfl⟩ := e.surjective m
    exact DFunLike.congr_fun hcomp x
  · intro f
    let l := DirectSum.toModule U P N (fun p => (B p).subtype.comp (f p))
    refine ⟨l.comp e.symm.toLinearMap,?_⟩
    funext p
    ext x
    change l (e.symm x.val) = (f p x).val
    rw [← hlof p x, e.symm_apply_apply]
    exact DirectSum.toModule_lof U (M := fun q : P => ↥(A q))
      (φ := fun q : P => (B q).subtype.comp (f q)) p x

/-- Projection to a joint component, using the internal direct sum of the actual module. -/
def projection (hM : IsInCategoryO K L H (nPos H Δ) M)
    (p : RootCoset H × (Subalgebra.center K U →ₐ[K] K)) :
    M →ₗ[U] Center.rootCentralComponent (M := M) H p :=
  (DirectSum.component U _ (fun q => Center.rootCentralComponent (M := M) H q) p).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (Center.rootCentralComponent (M := M) H))
      (internal H Δ hM)).symm.toLinearMap

theorem projection_same (hM : IsInCategoryO K L H (nPos H Δ) M)
    (p : RootCoset H × (Subalgebra.center K U →ₐ[K] K))
    (x : Center.rootCentralComponent (M := M) H p) : projection H Δ hM p x.val = x :=
  (internal H Δ hM).ofBijective_coeLinearMap_same x

theorem projection_other (hM : IsInCategoryO K L H (nPos H Δ) M)
    {p q : RootCoset H × (Subalgebra.center K U →ₐ[K] K)} (hne : q ≠ p)
    (x : Center.rootCentralComponent (M := M) H q) : projection H Δ hM p x.val = 0 :=
  (internal H Δ hM).ofBijective_coeLinearMap_of_ne hne x

/-- Every enveloping-linear map commutes with these projections and matching restrictions. -/
theorem projection_natural (hM : IsInCategoryO K L H (nPos H Δ) M)
    (hN : IsInCategoryO K L H (nPos H Δ) N) (f : M →ₗ[U] N)
    (p : RootCoset H × (Subalgebra.center K U →ₐ[K] K)) (x : M) :
    projection H Δ hN p (f x) = restrict H f p (projection H Δ hM p x) := by
  let I := RootCoset H × (Subalgebra.center K U →ₐ[K] K)
  let A := Center.rootCentralComponent (M := M) H
  let e : (⨁ q : I, A q) ≃ₗ[U] M := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) (internal H Δ hM)
  let l := (projection H Δ hN p).comp f
  let r := (restrict H f p).comp (projection H Δ hM p)
  have h : l.comp e.toLinearMap = r.comp e.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    intro y
    have hcoe : e (DirectSum.lof U I (fun j => A j) q y) = y.val :=
      DirectSum.coeLinearMap_lof A q y
    change projection H Δ hN p (f (e (DirectSum.lof U I (fun j => A j) q y))) =
      restrict H f p (projection H Δ hM p (e (DirectSum.lof U I (fun j => A j) q y)))
    rw [hcoe]
    by_cases he : q = p
    · subst q
      rw [projection_same H Δ hM p y]
      exact projection_same H Δ hN p (restrict H f p y)
    · rw [projection_other H Δ hM he y, map_zero]
      exact projection_other H Δ hN he (restrict H f q y)
  obtain ⟨z,rfl⟩ := e.surjective x
  exact DFunLike.congr_fun h z

/-- Every actual short exact sequence restricts to a short exact sequence on each joint component. -/
theorem shortExact_restrict {T : Type u}
    [AddCommGroup T] [Module K T] [Module U T] [IsScalarTower K U T] [SMulCommClass U K T]
    (hM : IsInCategoryO K L H (nPos H Δ) M) (hN : IsInCategoryO K L H (nPos H Δ) N)
    (hT : IsInCategoryO K L H (nPos H Δ) T) (f : M →ₗ[U] N) (g : N →ₗ[U] T)
    (hf : Function.Injective f) (hg : Function.Surjective g) (he : Function.Exact f g)
    (p : RootCoset H × (Subalgebra.center K U →ₐ[K] K)) :
    Function.Injective (restrict H f p) ∧ Function.Surjective (restrict H g p) ∧
      Function.Exact (restrict H f p) (restrict H g p) := by
  refine ⟨fun x y h => Subtype.ext (hf (congrArg Subtype.val h)), ?_, ?_⟩
  · intro y
    obtain ⟨x,hx⟩ := hg y.val
    refine ⟨projection H Δ hN p x,?_⟩
    rw [← projection_natural H Δ hN hT g p x, hx, projection_same H Δ hT p y]
  · intro y
    constructor
    · intro hy
      have hg0 : g y.val = 0 := congrArg Subtype.val hy
      obtain ⟨x,hx⟩ := (he y.val).mp hg0
      refine ⟨projection H Δ hM p x,?_⟩
      rw [← projection_natural H Δ hM hN f p x, hx, projection_same H Δ hN p y]
    · rintro ⟨x,rfl⟩
      exact Subtype.ext (he.apply_apply_eq_zero x.val)

/-- The actual joint component defines an endofunctor of category O. -/
def componentFunctor (p : RootCoset H × (Subalgebra.center K U →ₐ[K] K)) :
    CategoryO.{u,u,u} K L H (nPos H Δ) ⥤ CategoryO.{u,u,u} K L H (nPos H Δ) where
  obj X := by
    letI : IsNoetherianRing U := enveloping_isNoetherianRing
    let S := Center.rootCentralComponent (M := X.obj) H p
    exact ⟨ModuleCat.of U S, CategoryO.categoryOProperty_of_isInCategoryO H Δ (X.property.submodule S)⟩
  map f := ObjectProperty.homMk (ModuleCat.ofHom (restrict H f.hom.hom p))
  map_id X := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext rfl

/-- Restriction respects addition of morphisms. -/
instance componentFunctorAdditive (p : RootCoset H × (Subalgebra.center K U →ₐ[K] K)) :
    (componentFunctor H Δ p).Additive where
  map_add := rfl

/-- The component inclusions are natural in the ambient object. -/
def componentInclusion (p : RootCoset H × (Subalgebra.center K U →ₐ[K] K)) :
    componentFunctor H Δ p ⟶ 𝟭 _ where
  app X := ObjectProperty.homMk (ModuleCat.ofHom (Center.rootCentralComponent (M := X.obj) H p).subtype)
  naturality X Y f := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- The component projections form a natural transformation from the identity. -/
def componentProjection (p : RootCoset H × (Subalgebra.center K U →ₐ[K] K)) :
    𝟭 _ ⟶ componentFunctor H Δ p where
  app X := ObjectProperty.homMk (ModuleCat.ofHom (projection H Δ X.property p))
  naturality X Y f := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact projection_natural H Δ X.property Y.property f.hom.hom p

/-- Component inclusion is split by the natural projection. -/
theorem componentInclusion_projection (p : RootCoset H × (Subalgebra.center K U →ₐ[K] K)) :
    componentInclusion H Δ p ≫ componentProjection H Δ p = 𝟙 (componentFunctor H Δ p) := by
  apply NatTrans.ext
  funext X
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact projection_same H Δ X.property p

/-- Projection to a joint component preserves actual short exact sequences of O. -/
theorem componentFunctor_map_shortExact
    (p : RootCoset H × (Subalgebra.center K U →ₐ[K] K))
    {S : ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ))} (hS : S.ShortExact) :
    (S.map (componentFunctor H Δ p)).ShortExact := by
  have hf := (categoryO_mono_iff_injective H (nPos H Δ) S.f).mp hS.mono_f
  have hg := (categoryO_epi_iff_surjective H (nPos H Δ) S.g).mp hS.epi_g
  have he := NativeVermaExtensions.shortExact_function_exact H Δ hS
  obtain ⟨hi,hp,hex⟩ := shortExact_restrict H Δ S.X₁.property S.X₂.property S.X₃.property
    S.f.hom.hom S.g.hom.hom hf hg he p
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful (categoryOInclusion K L H (nPos H Δ))
  exact ModuleCat.shortComplex_shortExact _ hex hi hp

end BGG.JointComponentMaps
