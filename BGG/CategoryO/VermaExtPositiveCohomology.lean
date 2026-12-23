import BGG.CategoryO.RelativeBorelCECartan
import BGG.CategoryO.RelativeBorelCEResolution
import BGG.CategoryO.ResolutionExtCohomology
import BGG.CategoryO.VermaExtRelativeBorel
import BGG.Weight.WeightHomology

/-! Verma Ext computed by the ordinary positive nilradical cohomology in the source weight. -/

noncomputable section

namespace BGG.VermaExtPositiveCohomology

open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
open RelativeBorel RelativeBorelCECartan RelativeBorelPositiveCochains
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule
attribute [local instance] RelativeBorelCECartan.relativeExteriorRing RelativeBorelCECartan.relativeExteriorLie
attribute [local instance] RelativeBorelCECartan.coefficientRing RelativeBorelCECartan.coefficientLie

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "W" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "Hᵇ" => cartan H Δ
local notation "R" μ => RelativeBorelFreeCE.projectiveResolution H Δ μ
local notation "D[" n "," X "]" => coboundaryLie H Δ n X
local notation "Z[" n "," X "]" => LieModuleHom.ker (coboundaryLie H Δ n X)

attribute [local instance] ExtFinite.extFinite_enoughProjectives ExtFinite.extFinite_hasExt

local instance relativeHasExt :
    HasExt.{u+1} (RelativeWeightModules.Category.{u,u,u} K (bPos H Δ) (cartan H Δ)) :=
  HasExt.standard _

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

/-- Consecutive ordinary coboundaries compose to zero as Cartan maps. -/
theorem coboundary_squared (n : ℕ) (X : W) : D[n+1,X].comp D[n,X] = 0 := by
  apply LieModuleHom.ext
  intro f
  exact CEFreeCochains.differential_squared n f

/-- The Lie submodule of ordinary boundaries in the space of closed cochains. -/
def boundaries (X : W) : (n : ℕ) → LieSubmodule K Hᵇ Z[n,X]
  | 0 => ⊥
  | n+1 => WeightHomology.boundaries D[n,X] D[n+1,X] (coboundary_squared H Δ n X)

/-- Ordinary positive nilradical cohomology with its action induced from the Cartan on cochains. -/
abbrev Cohomology (n : ℕ) (X : W) := Z[n,X] ⧸ boundaries H Δ X n

/-- This cohomology uses the same scalar-linear quotient as the ordinary CE construction. -/
theorem cohomology_eq (n : ℕ) (X : W) :
    Cohomology H Δ n X =
      CEFreeCohomology.Cohomology (K := K) (L := nPos H Δ)
        (M := (RelativeBorelDual.positiveRestriction H Δ).obj X.obj) n := by
  cases n <;> rfl

variable (μ : H →ₗ[K] K)

/-- Relative cochains identify with the actual ordinary cochains of weight mu. -/
def cochainEquiv (n : ℕ) (X : W) :
    ((R μ).complex.X n ⟶ X) ≃ₗ[K]
      LieModule.weightSpace (Cochains H Δ n X) (restrictWeight H Δ μ) :=
  (ordinaryEquiv H Δ μ n X).trans
    (LinearEquiv.ofEq _ _ (weighted_eq_weightSpace H Δ μ n X))

theorem cochainEquiv_differential (n : ℕ) (X : W) (f : (R μ).complex.X n ⟶ X) :
    cochainEquiv H Δ μ (n+1) X (ResolutionExtCohomology.differential (K := K) (R μ) X n f) =
      weightSpaceMap D[n,X] (restrictWeight H Δ μ) (cochainEquiv H Δ μ n X f) := by
  apply Subtype.ext
  change ordinary H Δ μ (n+1) X ((R μ).complex.d (n+1) n ≫ f) =
    CEFreeCohomology.coboundary n (ordinary H Δ μ n X f)
  change ordinary H Δ μ (n+1) X
    ((RelativeBorelFreeCE.complex H Δ μ).d (n+1) n ≫ f) = _
  rw [RelativeBorelFreeCE.complex_d]
  exact ordinary_boundary H Δ μ n X f

/-- The relative cocycles identify with the mu weight space in the ordinary cocycles. -/
def cyclesEquiv (n : ℕ) (X : W) : ResolutionExtCohomology.cocycles (K := K) (R μ) X n ≃ₗ[K]
    LieModule.weightSpace Z[n,X] (restrictWeight H Δ μ) := by
  let e := cochainEquiv H Δ μ n X
  let e' := cochainEquiv H Δ μ (n+1) X
  let E : ResolutionExtCohomology.cocycles (K := K) (R μ) X n →ₗ[K]
      LieModule.weightSpace Z[n,X] (restrictWeight H Δ μ) :=
    { toFun := fun f => ⟨⟨(e f.val).val,by
        change D[n,X] (e f.val).val = 0
        have hf : ResolutionExtCohomology.differential (K := K) (R μ) X n f.val = 0 := f.property
        have he := cochainEquiv_differential H Δ μ n X f.val
        rw [hf,map_zero] at he
        exact congrArg Subtype.val he.symm⟩,by
        rw [LieModule.mem_weightSpace]
        intro h
        apply Subtype.ext
        exact (LieModule.mem_weightSpace _ _).mp (e f.val).property h⟩
      map_add' := fun f g => Subtype.ext (Subtype.ext (congrArg
        (fun z : LieModule.weightSpace (Cochains H Δ n X) (restrictWeight H Δ μ) => z.val)
        (e.map_add f.val g.val)))
      map_smul' := fun r f => Subtype.ext (Subtype.ext (congrArg
        (fun z : LieModule.weightSpace (Cochains H Δ n X) (restrictWeight H Δ μ) => z.val)
        (e.map_smul r f.val))) }
  apply LinearEquiv.ofBijective E
  constructor
  · intro f g h
    apply Subtype.ext
    apply e.injective
    exact Subtype.ext (congrArg (fun z => z.val.val) h)
  · intro q
    let q' : LieModule.weightSpace (Cochains H Δ n X) (restrictWeight H Δ μ) :=
      ⟨q.val.val,by
        rw [LieModule.mem_weightSpace]
        intro h
        exact congrArg Subtype.val ((LieModule.mem_weightSpace _ _).mp q.property h)⟩
    let f := e.symm q'
    have hf : e f = q' := e.apply_symm_apply q'
    have hclosed : ResolutionExtCohomology.differential (K := K) (R μ) X n f = 0 := by
      apply e'.injective
      rw [map_zero]
      rw [cochainEquiv_differential H Δ μ n X f,hf]
      exact Subtype.ext q.val.property
    exact ⟨⟨f,hclosed⟩,Subtype.ext (Subtype.ext (congrArg
      (fun z : LieModule.weightSpace (Cochains H Δ n X) (restrictWeight H Δ μ) => z.val) hf))⟩

/-- Under the cycle equivalence, an incoming relative differential is the incoming weighted map. -/
theorem cyclesEquiv_intoCycles (n : ℕ) (X : W) (f : (R μ).complex.X n ⟶ X) :
    cyclesEquiv H Δ μ (n+1) X (ResolutionExtCohomology.intoCycles (K := K) (R μ) X n f) =
      weightSpaceMap (WeightHomology.intoCycles D[n,X] D[n+1,X] (coboundary_squared H Δ n X))
        (restrictWeight H Δ μ) (cochainEquiv H Δ μ n X f) := by
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg
    (fun z : LieModule.weightSpace (Cochains H Δ (n+1) X) (restrictWeight H Δ μ) => z.val)
    (cochainEquiv_differential H Δ μ n X f)

/-- The degree-zero cycle weight maps isomorphically onto cohomology since it has no boundaries. -/
def weightZeroEquiv (X : W) :
    LieModule.weightSpace Z[0,X] (restrictWeight H Δ μ) ≃ₗ[K]
      LieModule.weightSpace (Cohomology H Δ 0 X) (restrictWeight H Δ μ) := by
  let B := boundaries H Δ X 0
  let q := weightSpaceMap (LieSubmodule.Quotient.mk' B) (restrictWeight H Δ μ)
  apply LinearEquiv.ofBijective q
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    apply Subtype.ext
    have hq := congrArg Subtype.val (LinearMap.mem_ker.mp hz)
    exact (LieSubmodule.Quotient.mk_eq_zero B).mp hq
  · exact weightSpaceMap_surjective ((cochains_semisimple H Δ 0 X).submodule Z[0,X])
      (LieSubmodule.Quotient.mk' B) (LieSubmodule.Quotient.surjective_mk' B) _

/-- The relative CE quotient computes the matching weight in ordinary positive cohomology. -/
def ceCohomologyEquiv (n : ℕ) (X : W) :
    ResolutionExtCohomology.Cohomology (K := K) (R μ) X n ≃ₗ[K]
      LieModule.weightSpace (Cohomology H Δ n X) (restrictWeight H Δ μ) := by
  cases n with
  | zero =>
    exact (Submodule.quotEquivOfEqBot _ rfl).trans
      ((cyclesEquiv H Δ μ 0 X).trans (weightZeroEquiv H Δ μ X))
  | succ n =>
    let e := cyclesEquiv H Δ μ (n+1) X
    let i := WeightHomology.intoCycles D[n,X] D[n+1,X] (coboundary_squared H Δ n X)
    let j := weightSpaceMap i (restrictWeight H Δ μ)
    have he : (ResolutionExtCohomology.boundaries (K := K) (R μ) X (n+1)).map e.toLinearMap =
        j.range := by
      ext z
      constructor
      · rintro ⟨_,⟨f,rfl⟩,rfl⟩
        exact ⟨cochainEquiv H Δ μ n X f,(cyclesEquiv_intoCycles H Δ μ n X f).symm⟩
      · rintro ⟨y,rfl⟩
        obtain ⟨f,rfl⟩ := (cochainEquiv H Δ μ n X).surjective y
        exact ⟨_,⟨f,rfl⟩,cyclesEquiv_intoCycles H Δ μ n X f⟩
    exact (Submodule.Quotient.equiv _ _ e he).trans
      (WeightHomology.weightHomologyEquiv D[n,X] D[n+1,X]
        (coboundary_squared H Δ n X) (cochains_semisimple H Δ n X)
        (cochains_semisimple H Δ (n+1) X) (restrictWeight H Δ μ))

/-- Humphreys 6.15(b): Ext from a Verma module is the source weight in ordinary positive cohomology. -/
def extEquiv (N : O) (n : ℕ) :
    Ext.{u} (NativeVermaExtensions.vermaObj H Δ μ) N n ≃ₗ[K]
      LieModule.weightSpace (Cohomology H Δ n ((fromO H Δ).obj N)) (restrictWeight H Δ μ) :=
  (VermaExtRelativeBorel.extEquiv H Δ μ N n).trans
    ((ResolutionExtCohomology.equiv (K := K) (R μ) ((fromO H Δ).obj N) n).symm.trans
      (ceCohomologyEquiv H Δ μ n ((fromO H Δ).obj N)))

end BGG.VermaExtPositiveCohomology

