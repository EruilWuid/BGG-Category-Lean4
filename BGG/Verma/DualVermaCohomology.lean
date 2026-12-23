import BGG.Verma.DualCochainFiniteSupport
import BGG.Lie.CEAcyclicCoefficients
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-! The ordinary positive-nilradical cohomology of a restricted-dual Verma vanishes above zero. -/

noncomputable section

namespace BGG.Verma.DualVermaCohomology

open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CEAugmentation CEFreeCochains CEFreeExt CEFreeCohomology
open DualCochainCoefficients DualCochainSelection DualCochainFiniteSupport
open scoped ModuleCat.Algebra TensorProduct Classical BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.lieRingModule Verma.lieModule
attribute [local instance] DualCochainCoefficients.fullPositive DualCochainCoefficients.restrictedPositive
  DualCochainCoefficients.fullPositiveTower DualCochainCoefficients.restrictedPositiveTower
  DualCochainCoefficients.fullPositiveComm DualCochainCoefficients.restrictedPositiveComm
  CEAugmentation.freeTrivialModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "U₊" => UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "Free" n => (U₊ ⊗[K] (⋀[K]^n (nPos H Δ)))
local notation "D" => Module.Dual K (Verma.Space H Δ μ)
local notation "Q" => Restricted H Δ μ

local instance positiveHasExt : HasExt.{u} (ModuleCat.{u} U₊) :=
  hasExt_of_enoughProjectives.{u} _

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

/-- A closed equivariant cochain with full-dual Verma coefficients has a primitive. -/
theorem full_hom_exact (n : ℕ) (f : (Free (n+1)) →ₗ[U₊] D)
    (hf : f.comp (freeBoundaryU (n+1)) = 0) :
    ∃ g : (Free n) →ₗ[U₊] D, g.comp (freeBoundaryU n) = f := by
  let c := cochainEquiv (K := K) (L := nPos H Δ) (M := D) (n+1) f
  have hc : differential (n+1) c = 0 := by
    unfold differential
    change cochainEquiv (n+2) (((cochainEquiv (n+1)).symm c).comp (freeBoundaryU (n+1))) = _
    dsimp only [c]
    rw [LinearEquiv.symm_apply_apply,hf,map_zero]
  let b := Module.finBasis K (nPos H Δ)
  letI : Injective (ModuleCat.of U₊ D) := injective_full H Δ μ
  obtain ⟨g,hg⟩ := (classOf_succ_eq_zero_iff b n c hc).mp
    (Ext.eq_zero_of_injective (classOf b (n+1) c hc))
  refine ⟨extend g,?_⟩
  rw [← extend_differential,hg]
  exact (cochainEquiv (n+1)).symm_apply_apply f

/-- Every closed equivariant cochain with restricted-dual coefficients has a restricted primitive. -/
theorem restricted_hom_exact (n : ℕ) (f : (Free (n+1)) →ₗ[U₊] Q)
    (hf : f.comp (freeBoundaryU (n+1)) = 0) :
    ∃ g : (Free n) →ₗ[U₊] Q, g.comp (freeBoundaryU n) = f := by
  let F := (inclusion H Δ μ).comp f
  have hF : F.comp (freeBoundaryU (n+1)) = 0 := by
    dsimp only [F]
    rw [LinearMap.comp_assoc,hf,LinearMap.comp_zero]
  obtain ⟨g,hg⟩ := full_hom_exact H Δ μ n F hF
  obtain ⟨S,hS⟩ := exists_sum_selected H Δ μ (n+1) f
  refine ⟨∑ α ∈ S, selected H Δ μ n α g,?_⟩
  apply LinearMap.ext
  intro z
  change (∑ α ∈ S, selected H Δ μ n α g) (freeBoundaryU n z) = f z
  rw [LinearMap.sum_apply]
  calc
    _ = ∑ α ∈ S, selected H Δ μ (n+1) α (g.comp (freeBoundaryU n)) z := by
      apply Finset.sum_congr rfl
      intro α _
      exact LinearMap.congr_fun (selected_boundary H Δ μ n α g).symm z
    _ = f z := by
      rw [hg,← LinearMap.sum_apply]
      exact LinearMap.congr_fun hS z

/-- The ordinary positive-nilradical coboundary onto closed positive-degree cochains is surjective. -/
theorem exists_primitive (n : ℕ)
    (f : (⋀[K]^(n+1) (nPos H Δ)) →ₗ[K] Q)
    (hf : coboundary (n+1) f = 0) :
    ∃ g : (⋀[K]^n (nPos H Δ)) →ₗ[K] Q, coboundary n g = f := by
  have h : (extend f).comp (freeBoundaryU (n+1)) = 0 := by
    rw [← extend_differential, show differential (n+1) f = 0 from hf]
    exact (cochainEquiv (n+2)).symm.map_zero
  obtain ⟨g,hg⟩ := restricted_hom_exact H Δ μ n (extend f) h
  refine ⟨cochainEquiv n g,?_⟩
  change cochainEquiv (n+1) (((cochainEquiv n).symm (cochainEquiv n g)).comp (freeBoundaryU n)) = f
  rw [LinearEquiv.symm_apply_apply,hg]
  exact (cochainEquiv (n+1)).apply_symm_apply f

/-- All positive-degree ordinary cohomology of the actual restricted-dual Verma vanishes. -/
theorem cohomology_subsingleton (n : ℕ) :
    Subsingleton (Cohomology (K := K) (L := nPos H Δ) (M := Q) (n+1)) := by
  exact CEAcyclicCoefficients.cohomology_subsingleton (K := K) (L := nPos H Δ)
    (A := Q) (exists_primitive H Δ μ) n

end BGG.Verma.DualVermaCohomology