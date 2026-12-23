import BGG.CategoryO.PositiveCohomologyNaturality
import BGG.CategoryO.ResolutionExtNaturality

/-! Humphreys 6.15(b): the actual positive-cohomology comparison is natural in the target. -/

noncomputable section

namespace BGG.VermaExtPositiveCohomology

open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
open RelativeBorel RelativeBorelCECartan RelativeBorelPositiveCochains RelativeBorelFreeCE
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule
attribute [local instance] RelativeBorelCECartan.relativeExteriorRing RelativeBorelCECartan.relativeExteriorLie
attribute [local instance] RelativeBorelCECartan.coefficientRing RelativeBorelCECartan.coefficientLie
attribute [local instance] ExtFinite.extFinite_enoughProjectives ExtFinite.extFinite_hasExt

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

private abbrev NaturalityBorelCategory := RelativeWeightModules.Category.{u,u,u} K (bPos H Δ) (cartan H Δ)
private abbrev NaturalityCategoryO := CategoryO.{u,u,u} K L H (nPos H Δ)
local notation "W" => NaturalityBorelCategory H Δ
local notation "O" => NaturalityCategoryO H Δ
local notation "R" => RelativeBorelFreeCE.projectiveResolution H Δ μ
local notation "J" => fromO H Δ
local notation "Z[" n "," X "]" => LieModuleHom.ker (coboundaryLie H Δ n X)

local instance relativeNaturalityHasExt : HasExt.{u+1} W := HasExt.standard _

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

/-- The ordinary cochain representation is compatible with postcomposition on the target. -/
theorem ordinary_natural (n : ℕ) {X Y : W} (g : X ⟶ Y) (f : (R).complex.X n ⟶ X) :
    ordinary H Δ μ n Y (f ≫ g) = (positiveCoefficientMap H Δ g).toLinearMap.comp (ordinary H Δ μ n X f) := by
  apply (positiveBasis H Δ n).ext
  intro i
  apply (RelativeBorelDual.positiveScalars H Δ Y.obj).injective
  rw [ordinary_basis,LinearMap.comp_apply]
  change g.hom.hom (f.hom.hom (generator H Δ μ n i)) =
    g.hom.hom (RelativeBorelDual.positiveScalars H Δ X.obj (ordinary H Δ μ n X f (positiveBasis H Δ n i)))
  rw [ordinary_basis]
  rfl

/-- On a class represented by a resolution cocycle, the ordinary weight-class comparison
has the evident quotient representative. -/
theorem ceCohomologyEquiv_mk_value (n : ℕ) (X : W) (c : ResolutionExtCohomology.cocycles (K := K) R X n) :
    (ceCohomologyEquiv H Δ μ n X ((ResolutionExtCohomology.boundaries (K := K) R X n).mkQ c)).val =
      LieSubmodule.Quotient.mk' (boundaries H Δ X n) ((cyclesEquiv H Δ μ n X c).val) := by
  cases n <;> rfl

private theorem ceCohomologyEquiv_natural_mk (n : ℕ) {X Y : W} (g : X ⟶ Y)
    (f : ResolutionExtCohomology.cocycles (K := K) R X n) :
    ceCohomologyEquiv H Δ μ n Y (ResolutionExtCohomology.postcomposeCohomology (K := K) R g n
      ((ResolutionExtCohomology.boundaries (K := K) R X n).mkQ f)) =
      weightSpaceMap (positiveCohomologyMap H Δ g n) (restrictWeight H Δ μ)
        (ceCohomologyEquiv H Δ μ n X ((ResolutionExtCohomology.boundaries (K := K) R X n).mkQ f)) := by
  let x : Z[n,X] := (cyclesEquiv H Δ μ n X f).val
  let y : Z[n,Y] := (cyclesEquiv H Δ μ n Y (ResolutionExtCohomology.postcomposeCycles (K := K) R g n f)).val
  let qX := LieSubmodule.Quotient.mk' (boundaries H Δ X n)
  let qY := LieSubmodule.Quotient.mk' (boundaries H Δ Y n)
  let q := (ResolutionExtCohomology.boundaries (K := K) R X n).mkQ f
  let cY := ceCohomologyEquiv H Δ μ n Y
  have hy : y = positiveCyclesMap H Δ g n x := Subtype.ext (ordinary_natural H Δ μ n g f.val)
  have hv : (cY (ResolutionExtCohomology.postcomposeCohomology (K := K) R g n q)).val =
      positiveCohomologyMap H Δ g n (ceCohomologyEquiv H Δ μ n X q).val := by
    calc
      _ = (cY ((ResolutionExtCohomology.boundaries (K := K) R Y n).mkQ
          (ResolutionExtCohomology.postcomposeCycles (K := K) R g n f))).val :=
        congrArg (fun t : ResolutionExtCohomology.Cohomology (K := K) R Y n => (cY t).val)
          (ResolutionExtCohomology.postcomposeCohomology_mk (K := K) R g n f)
      _ = qY y := ceCohomologyEquiv_mk_value H Δ μ n Y _
      _ = qY (positiveCyclesMap H Δ g n x) := congrArg qY hy
      _ = positiveCohomologyMap H Δ g n (qX x) := (positiveCohomologyMap_mk H Δ g n x).symm
      _ = _ := congrArg (positiveCohomologyMap H Δ g n) (ceCohomologyEquiv_mk_value H Δ μ n X f).symm
  exact Subtype.ext hv

/-- The comparison from resolution cohomology commutes with the actual ordinary cohomology maps. -/
theorem ceCohomologyEquiv_natural (n : ℕ) {X Y : W} (g : X ⟶ Y)
    (c : ResolutionExtCohomology.Cohomology (K := K) R X n) :
    ceCohomologyEquiv H Δ μ n Y (ResolutionExtCohomology.postcomposeCohomology (K := K) R g n c) =
      weightSpaceMap (positiveCohomologyMap H Δ g n) (restrictWeight H Δ μ)
        (ceCohomologyEquiv H Δ μ n X c) := by
  let P (t : ResolutionExtCohomology.Cohomology (K := K) R X n) : Prop :=
    ceCohomologyEquiv H Δ μ n Y (ResolutionExtCohomology.postcomposeCohomology (K := K) R g n t) =
      weightSpaceMap (positiveCohomologyMap H Δ g n) (restrictWeight H Δ μ)
        (ceCohomologyEquiv H Δ μ n X t)
  exact ResolutionExtCohomology.cohomology_induction (K := K) R n (P := P) c
    (ceCohomologyEquiv_natural_mk H Δ μ n g)

/-- The ordinary positive-cohomology computation is natural on the relative Borel Ext groups. -/
theorem relativeExt_comparison_natural (n : ℕ) {X Y : W} (g : X ⟶ Y)
    (a : Ext.{u+1} (line H Δ μ) X n) :
    ceCohomologyEquiv H Δ μ n Y ((ResolutionExtCohomology.equiv (K := K) R Y n).symm
      (a.comp (Ext.mk₀ g) (add_zero n))) =
    weightSpaceMap (positiveCohomologyMap H Δ g n) (restrictWeight H Δ μ)
      (ceCohomologyEquiv H Δ μ n X ((ResolutionExtCohomology.equiv (K := K) R X n).symm a)) := by
  let eX := ResolutionExtCohomology.equiv (K := K) R X n
  let eY := ResolutionExtCohomology.equiv (K := K) R Y n
  let c := eX.symm a
  have h : eY (ResolutionExtCohomology.postcomposeCohomology (K := K) R g n c) =
      a.comp (Ext.mk₀ g) (add_zero n) :=
    (ResolutionExtCohomology.equiv_natural (K := K) R g n c).trans
      (congrArg (fun x : Ext.{u+1} (line H Δ μ) X n => x.comp (Ext.mk₀ g) (add_zero n)) (eX.apply_symm_apply a))
  have h' := eY.injective ((eY.apply_symm_apply (a.comp (Ext.mk₀ g) (add_zero n))).trans h.symm)
  exact (congrArg (ceCohomologyEquiv H Δ μ n Y) h').trans (ceCohomologyEquiv_natural H Δ μ n g c)

/-- The native Verma Ext comparison is natural for every actual category O target morphism. -/
theorem extEquiv_natural {M N : O} (g : M ⟶ N) (n : ℕ)
    (x : Ext.{u} (NativeVermaExtensions.vermaObj H Δ μ) M n) :
    extEquiv H Δ μ N n (x.comp (Ext.mk₀ g) (add_zero n)) =
      weightSpaceMap (positiveCohomologyMap H Δ ((J).map g) n) (restrictWeight H Δ μ)
        (extEquiv H Δ μ M n x) := by
  let Y := (J).obj N
  let c := (ResolutionExtCohomology.equiv (K := K) R Y n).symm.trans (ceCohomologyEquiv H Δ μ n Y)
  exact (congrArg c (VermaExtRelativeBorel.extEquiv_natural H Δ μ g n x)).trans
    (relativeExt_comparison_natural H Δ μ n ((J).map g) (VermaExtRelativeBorel.extEquiv H Δ μ M n x))

end BGG.VermaExtPositiveCohomology
