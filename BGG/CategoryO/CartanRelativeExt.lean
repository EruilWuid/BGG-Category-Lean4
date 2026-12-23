import BGG.CategoryO.ResolutionExtCohomology
import BGG.Lie.CartanRelativeExactness

/-! Relative cohomology with ambient Cartan-weight coefficients computes Ext from the trivial object. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
open RelativeWeightProjective
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "W" => AmbientWeightCategory H
local notation "R" => projectiveResolution H Δ

local instance ambientHasExt : HasExt.{u+1} W := HasExt.standard _

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

/-- The Hom complex of the relative projective resolution has the actual Cartan-relative cochains. -/
def resolutionCochainEquiv (M : W) (n : ℕ) :
    ((R).complex.X n ⟶ M) ≃ₗ[K] RelativeCochains (M := M.obj) H n :=
  termHomEquiv H Δ n M

theorem resolutionCochainEquiv_differential (M : W) (n : ℕ) (f : (R).complex.X n ⟶ M) :
    resolutionCochainEquiv H Δ M (n+1) (ResolutionExtCohomology.differential (K := K) R M n f) =
      relativeDifferential H Δ n (resolutionCochainEquiv H Δ M n f) := by
  change termHomEquiv H Δ (n+1) M ((projectiveComplex H Δ).d (n+1) n ≫ f) = _
  rw [projectiveComplex_d]
  exact termHomEquiv_boundary H Δ n M f

/-- The cochain equivalence restricts to the actual closed cochains. -/
def resolutionCyclesEquiv (M : W) (n : ℕ) : ResolutionExtCohomology.cocycles (K := K) R M n ≃ₗ[K]
    relativeCocycles (M := M.obj) H Δ n := by
  let e := resolutionCochainEquiv H Δ M n
  let e' := resolutionCochainEquiv H Δ M (n+1)
  apply e.ofSubmodules
  ext x
  constructor
  · rintro ⟨f,hf,rfl⟩
    change relativeDifferential H Δ n (e f) = 0
    rw [← resolutionCochainEquiv_differential H Δ M n f,LinearMap.mem_ker.mp hf,map_zero]
  · intro hx
    obtain ⟨f,rfl⟩ := e.surjective x
    refine ⟨f,LinearMap.mem_ker.mpr ?_,rfl⟩
    apply e'.injective
    rw [map_zero]
    exact (resolutionCochainEquiv_differential H Δ M n f).trans hx

theorem resolutionCyclesEquiv_intoCycles (M : W) (n : ℕ) (f : (R).complex.X n ⟶ M) :
    resolutionCyclesEquiv H Δ M (n+1) (ResolutionExtCohomology.intoCycles (K := K) R M n f) =
      relativeIntoCycles H Δ n (resolutionCochainEquiv H Δ M n f) := by
  apply Subtype.ext
  change ((resolutionCochainEquiv H Δ M (n+1)).ofSubmodules _ _ _ _).val = _
  rw [LinearEquiv.ofSubmodules_apply]
  exact resolutionCochainEquiv_differential H Δ M n f

/-- The native projective cochain quotient is the ordinary relative CE cohomology quotient. -/
def resolutionCohomologyEquiv (M : W) (n : ℕ) : ResolutionExtCohomology.Cohomology (K := K) R M n ≃ₗ[K]
    RelativeCohomology (M := M.obj) H Δ n := by
  apply Submodule.Quotient.equiv _ _ (resolutionCyclesEquiv H Δ M n)
  cases n with
  | zero => exact Submodule.map_bot _
  | succ n =>
    change (ResolutionExtCohomology.intoCycles (K := K) R M n).range.map
      (resolutionCyclesEquiv H Δ M (n+1)).toLinearMap = (relativeIntoCycles (M := M.obj) H Δ n).range
    ext x
    constructor
    · rintro ⟨_,⟨f,rfl⟩,rfl⟩
      exact ⟨resolutionCochainEquiv H Δ M n f,(resolutionCyclesEquiv_intoCycles H Δ M n f).symm⟩
    · rintro ⟨c,rfl⟩
      obtain ⟨f,rfl⟩ := (resolutionCochainEquiv H Δ M n).surjective c
      exact ⟨_,⟨f,rfl⟩,resolutionCyclesEquiv_intoCycles H Δ M n f⟩

/-- Native ambient Ext out of the trivial object is relative Cartan CE cohomology in every degree. -/
def trivialExtEquiv (M : W) (n : ℕ) : Ext.{u+1} (trivialObject H) M n ≃ₗ[K]
    RelativeCohomology (M := M.obj) H Δ n :=
  (ResolutionExtCohomology.equiv (K := K) R M n).symm.trans (resolutionCohomologyEquiv H Δ M n)

end BGG.Lie.CartanQuotient
