import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.LinearAlgebra.Isomorphisms

/-! The native Ext of a projective resolution as a linear cochain quotient. -/

noncomputable section

namespace BGG.ResolutionExtCohomology

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u v w

variable {K : Type*} [Field K] {C : Type u} [Category.{v} C] [Abelian C] [Linear K C]
  [HasExt.{w} C] {X : C} (R : ProjectiveResolution X) (Y : C)

set_option maxHeartbeats 1900000

/-- Apply Hom into the target to the resolution differential. -/
def differential (n : ℕ) : (R.complex.X n ⟶ Y) →ₗ[K] (R.complex.X (n+1) ⟶ Y) where
  toFun f := R.complex.d (n+1) n ≫ f
  map_add' f g := Preadditive.comp_add _ _ _ _ f g
  map_smul' a f := Linear.comp_smul _ _ _ _ a f

theorem differential_squared (n : ℕ) (f : R.complex.X n ⟶ Y) :
    differential (K := K) R Y (n+1) (differential (K := K) R Y n f) = 0 := by
  change R.complex.d (n+2) (n+1) ≫ R.complex.d (n+1) n ≫ f = 0
  rw [← Category.assoc,R.complex.d_comp_d,zero_comp]

/-- Closed cochains are the kernel of the outgoing differential. -/
def cocycles (n : ℕ) : Submodule K (R.complex.X n ⟶ Y) := (differential (K := K) R Y n).ker

/-- Restrict the codomain of the incoming map to cocycles. -/
def intoCycles (n : ℕ) : (R.complex.X n ⟶ Y) →ₗ[K] cocycles (K := K) R Y (n+1) :=
  (differential (K := K) R Y n).codRestrict _ (differential_squared (K := K) R Y n)

/-- There are no boundaries in degree zero. -/
def boundaries : (n : ℕ) → Submodule K (cocycles (K := K) R Y n)
  | 0 => ⊥
  | n+1 => (intoCycles (K := K) R Y n).range

abbrev Cohomology (n : ℕ) := cocycles (K := K) R Y n ⧸ boundaries (K := K) R Y n

/-- A closed cochain represents its native Ext class. -/
def classOf {n : ℕ} (f : cocycles (K := K) R Y n) : Ext.{w} X Y n :=
  R.extMk f.val (n+1) rfl f.property

/-- The map taking a closed cochain to its Ext class is linear. -/
def classMap (n : ℕ) : cocycles (K := K) R Y n →ₗ[K] Ext.{w} X Y n where
  toFun f := classOf R Y f
  map_add' f g := by
    exact (ProjectiveResolution.add_extMk R f.val g.val (n+1) rfl f.property g.property).symm
  map_smul' a f := by
    let g : Y ⟶ Y := a • 𝟙 Y
    have hc : R.complex.d (n+1) n ≫ (f.val ≫ g) = 0 := by
      rw [← Category.assoc,show R.complex.d (n+1) n ≫ f.val = 0 from f.property,zero_comp]
    let f' : cocycles (K := K) R Y n := ⟨f.val ≫ g,hc⟩
    have hext : a • classOf R Y f = classOf R Y f' :=
      (Ext.smul_eq_comp_mk₀ (classOf R Y f) a).trans
        (ProjectiveResolution.extMk_comp_mk₀ R f.val (n+1) rfl f.property g)
    have he : f.val ≫ (a • 𝟙 Y) = a • f.val := by rw [Linear.comp_smul,Category.comp_id]
    exact ((congrArg (classOf R Y (n := n)) (Subtype.ext he.symm : a • f = f')).trans hext.symm)

theorem classMap_surjective (n : ℕ) : Function.Surjective (classMap (K := K) R Y n) := by
  intro a
  obtain ⟨f,hf,he⟩ := ProjectiveResolution.extMk_surjective R a (n+1) rfl
  exact ⟨⟨f,hf⟩,he⟩

theorem classMap_ker (n : ℕ) :
    (classMap (K := K) R Y (n+1)).ker = boundaries (K := K) R Y (n+1) := by
  ext f
  change R.extMk f.val (n+2) rfl f.property = 0 ↔
    ∃ g, intoCycles (K := K) R Y n g = f
  rw [ProjectiveResolution.extMk_eq_zero_iff R f.val (n+2) rfl f.property n rfl]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g,Subtype.ext hg⟩
  · rintro ⟨g,hg⟩
    exact ⟨g,congrArg Subtype.val hg⟩

/-- In degree zero closed cochains are the ordinary target-valued maps from the resolved object. -/
def zeroEquiv : (X ⟶ Y) ≃ₗ[K] cocycles (K := K) R Y 0 := by
  let π : R.complex.X 0 ⟶ X := R.π.f 0
  have hπ : R.complex.d 1 0 ≫ π = 0 := R.complex_d_comp_π_f_zero
  let F : (X ⟶ Y) →ₗ[K] cocycles (K := K) R Y 0 :=
    { toFun := fun f => ⟨π ≫ f,by
        change R.complex.d 1 0 ≫ π ≫ f = 0
        rw [← Category.assoc,hπ,zero_comp]⟩
      map_add' := fun f g => Subtype.ext (Preadditive.comp_add _ _ _ _ f g)
      map_smul' := fun a f => Subtype.ext (Linear.comp_smul _ _ _ _ a f) }
  apply LinearEquiv.ofBijective F
  constructor
  · intro f g h
    exact (cancel_epi (R.π.f 0)).mp (congrArg Subtype.val h)
  · intro f
    let s := CokernelCofork.ofπ f.val f.property
    exact ⟨R.isColimitCokernelCofork.desc s,Subtype.ext
      (R.isColimitCokernelCofork.fac s WalkingParallelPair.one)⟩

/-- The native Ext group is the ordinary cochain quotient from any actual projective resolution. -/
def equiv (n : ℕ) : Cohomology (K := K) R Y n ≃ₗ[K] Ext.{w} X Y n := by
  cases n with
  | zero =>
    exact (Submodule.quotEquivOfEqBot _ rfl).trans
      ((zeroEquiv (K := K) R Y).symm.trans (Ext.linearEquiv₀ (R := K)).symm)
  | succ n =>
    exact (Submodule.quotEquivOfEq _ _ (classMap_ker (K := K) R Y n).symm).trans
      (LinearMap.quotKerEquivOfSurjective (classMap (K := K) R Y (n+1)) (classMap_surjective (K := K) R Y (n+1)))

end BGG.ResolutionExtCohomology
