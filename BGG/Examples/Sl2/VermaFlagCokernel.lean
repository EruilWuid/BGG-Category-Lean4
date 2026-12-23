import BGG.Examples.Sl2.IntegralLattice
import BGG.CategoryO.StandardFiltrationExtension
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A monomorphism between Verma-filtered objects with non-Verma-filtered cokernel (§3.7). -/
noncomputable section
namespace BGG.Sl2.Verma
open Module
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The explicit rank-one Verma modules have countably infinite bases. -/
theorem delta_not_finite (μ : ℂ) : ¬ Module.Finite ℂ (Delta μ) := by
  intro h
  let : Finite ℕ := (quotientBasis μ).linearIndependent.finite
  exact not_finite ℕ

/-- A nonzero finite-dimensional module cannot carry a flag by rank-one Vermas. -/
theorem no_finite_verma_flag (M : Type*) [AddCommGroup M] [Module ℂ M] [Module U M]
    [IsScalarTower ℂ U M] [SMulCommClass U ℂ M] [Module.Finite ℂ M] [Nontrivial M] :
    IsEmpty (StandardFiltration (A := U) Delta M) := by
  constructor
  intro F
  have hn : 0 < F.length := by
    by_contra! hh
    have he := F.exhaustive
    rw [Nat.eq_zero_of_le_zero hh,F.zero] at he
    exact bot_ne_top he
  let I := F.step 1
  have hz : (F.step 0).comap I.subtype = ⊥ := by
    rw [F.zero,Submodule.comap_bot,Submodule.ker_subtype]
  let e : I ≃ₗ[U] Delta (F.label ⟨0,hn⟩) :=
    (Submodule.quotEquivOfEqBot _ hz).symm.trans (F.factor ⟨0,hn⟩)
  let i := I.subtype.comp e.symm.toLinearMap
  apply delta_not_finite (F.label ⟨0,hn⟩)
  exact Module.Finite.of_injective (i.restrictScalars ℂ) (I.subtype_injective.comp e.symm.injective)

/-- The reflected Verma inclusion over the full enveloping algebra. -/
def reflectedInclusion (m : ℕ) : Delta (-(m : ℂ)-2) →ₗ[U] Delta (m : ℂ) :=
  (integralKernel m).subtype.comp (reflectedKernelEquiv m).toLinearMap

theorem reflectedInclusion_range (m : ℕ) : (reflectedInclusion m).range = integralKernel m := by
  rw [reflectedInclusion,LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (reflectedKernelEquiv m).surjective,
    Submodule.map_top,Submodule.range_subtype]

/-- The cokernel is the finite simple model of dimension m+1. -/
def reflectedCokernelEquiv (m : ℕ) :
    (Delta (m : ℂ) ⧸ (reflectedInclusion m).range) ≃ₗ[ℂ] FiniteSpace m := by
  let := BGG.envelopingModule (finiteRepresentation m)
  let := BGG.envelopingModule_isScalarTower (finiteRepresentation m)
  let p := BGG.Induction.linearOfIota (L := Algebra) (projection m) (fun x z =>
    (projection_ι_smul m x z).trans
      (BGG.envelopingModule_ι_smul (finiteRepresentation m) x (projection m z)).symm)
  have he : (reflectedInclusion m).range = p.ker := by
    rw [reflectedInclusion_range]
    ext x
    rfl
  exact ((Submodule.quotEquivOfEq _ _ he).trans
    (p.quotKerEquivOfSurjective (projection_surjective m))).restrictScalars ℂ

/-- For every m the inclusion between one-step flags has a nonzero
finite-dimensional cokernel, hence no Verma flag on the quotient. -/
theorem reflected_cokernel_counterexample (m : ℕ) :
    Function.Injective (reflectedInclusion m) ∧
    Nonempty (StandardFiltration (A := U) Delta (Delta (-(m : ℂ)-2))) ∧
    Nonempty (StandardFiltration (A := U) Delta (Delta (m : ℂ))) ∧
    IsEmpty (StandardFiltration (A := U) Delta
      (Delta (m : ℂ) ⧸ (reflectedInclusion m).range)) := by
  refine ⟨(integralKernel m).subtype_injective.comp (reflectedKernelEquiv m).injective,
    ⟨StandardFiltration.single _ (LinearEquiv.refl U _)⟩,
    ⟨StandardFiltration.single _ (LinearEquiv.refl U _)⟩,?_⟩
  let Q := Delta (m : ℂ) ⧸ (reflectedInclusion m).range
  let e := reflectedCokernelEquiv m
  let : Module.Finite ℂ Q := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let : Nontrivial Q := e.symm.injective.nontrivial
  exact no_finite_verma_flag Q

end BGG.Sl2.Verma
