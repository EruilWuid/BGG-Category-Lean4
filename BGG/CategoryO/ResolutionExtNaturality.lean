import BGG.CategoryO.ResolutionExtCohomology

/-! Naturality in the target of the actual projective-resolution Ext comparison. -/

noncomputable section

namespace BGG.ResolutionExtCohomology

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u v w

variable {K : Type*} [Field K] {C : Type u} [Category.{v} C] [Abelian C] [Linear K C]
  [HasExt.{w} C] {X Y Z : C} (R : ProjectiveResolution X) (g : Y ⟶ Z)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Postcomposition by an actual target map preserves the resolution cocycle equation. -/
def postcomposeCycles (n : ℕ) : cocycles (K := K) R Y n →ₗ[K] cocycles (K := K) R Z n where
  toFun f := ⟨f.val ≫ g,by
    change R.complex.d (n+1) n ≫ (f.val ≫ g) = 0
    rw [← Category.assoc,show R.complex.d (n+1) n ≫ f.val = 0 from f.property,zero_comp]⟩
  map_add' f h := Subtype.ext (Preadditive.add_comp _ _ _ _ _ g)
  map_smul' a f := by
    apply Subtype.ext
    change (a • f.val) ≫ g = a • (f.val ≫ g)
    exact Linear.smul_comp _ _ _ a f.val g

theorem postcomposeCycles_mem_boundaries (n : ℕ) {f : cocycles (K := K) R Y n}
    (hf : f ∈ boundaries (K := K) R Y n) :
    postcomposeCycles (K := K) R g n f ∈ boundaries (K := K) R Z n := by
  cases n with
  | zero =>
    change f ∈ (⊥ : Submodule K (cocycles (K := K) R Y 0)) at hf
    have he : f = 0 := by simpa using hf
    rw [he,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    change f ∈ (intoCycles (K := K) R Y n).range at hf
    obtain ⟨a,rfl⟩ := hf
    refine ⟨a ≫ g,?_⟩
    apply Subtype.ext
    change R.complex.d (n+1) n ≫ (a ≫ g) = (R.complex.d (n+1) n ≫ a) ≫ g
    exact (Category.assoc _ _ _).symm

/-- The usual map on the projective cochain quotient. -/
def postcomposeCohomology (n : ℕ) : Cohomology (K := K) R Y n →ₗ[K] Cohomology (K := K) R Z n :=
  (boundaries (K := K) R Y n).mapQ (boundaries (K := K) R Z n) (postcomposeCycles (K := K) R g n)
    (fun _ h => postcomposeCycles_mem_boundaries (K := K) R g n h)

theorem postcomposeCohomology_mk (n : ℕ) (c : cocycles (K := K) R Y n) :
    postcomposeCohomology (K := K) R g n ((boundaries (K := K) R Y n).mkQ c) =
      (boundaries (K := K) R Z n).mkQ (postcomposeCycles (K := K) R g n c) := rfl

/-- To prove a property of resolution cohomology, it suffices to check closed representatives. -/
theorem cohomology_induction (n : ℕ) {P : Cohomology (K := K) R Y n → Prop}
    (c : Cohomology (K := K) R Y n) (h : ∀ f, P ((boundaries (K := K) R Y n).mkQ f)) : P c := by
  obtain ⟨f,rfl⟩ := (boundaries (K := K) R Y n).mkQ_surjective c
  exact h f

/-- Resolution cohomology and native Ext give the same actual map for every target morphism. -/
theorem equiv_natural (n : ℕ) (c : Cohomology (K := K) R Y n) :
    equiv (K := K) R Z n (postcomposeCohomology (K := K) R g n c) =
      (equiv (K := K) R Y n c).comp (Ext.mk₀ g) (add_zero n) := by
  obtain ⟨f,rfl⟩ := (boundaries (K := K) R Y n).mkQ_surjective c
  rw [postcomposeCohomology_mk]
  cases n with
  | zero =>
    let a := (zeroEquiv (K := K) R Y).symm f
    have ha : R.π.f 0 ≫ a = f.val :=
      congrArg Subtype.val ((zeroEquiv (K := K) R Y).apply_symm_apply f)
    have he : (zeroEquiv (K := K) R Z).symm (postcomposeCycles (K := K) R g 0 f) = a ≫ g := by
      apply (zeroEquiv (K := K) R Z).injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      change f.val ≫ g = R.π.f 0 ≫ (a ≫ g)
      rw [← Category.assoc,ha]
    change Ext.mk₀ ((zeroEquiv (K := K) R Z).symm (postcomposeCycles (K := K) R g 0 f)) =
      (Ext.mk₀ a).comp (Ext.mk₀ g) (add_zero 0)
    rw [he,Ext.mk₀_comp_mk₀]
  | succ n =>
    change classOf R Z (postcomposeCycles (K := K) R g (n+1) f) =
      (classOf R Y f).comp (Ext.mk₀ g) (add_zero (n+1))
    exact (ProjectiveResolution.extMk_comp_mk₀ R f.val (n+2) rfl f.property g).symm

end BGG.ResolutionExtCohomology
