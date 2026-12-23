import BGG.CategoryO.ArbitraryVermaExtBounds
import BGG.CategoryO.VermaExtPositiveCohomology

/-! Transfer of the two strong-linkage bounds to ordinary cohomology of the
positive nilradical, with the actual Cartan action, as at the end of §6.15. -/
set_option Elab.async false
noncomputable section
namespace BGG.StrongLinkageDistance
open Verma VermaFiniteProjectiveDimension
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
attribute [local instance] VermaHigherExtBounds.linkage_noetherian
  VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt
local notation "V" => NativeVermaExtensions.vermaObj H Δ
local notation "S" => NativeVermaExtensions.simpleObj H Δ
local notation "O" => CategoryO K L H (nPos H Δ)

open RelativeBorel RelativeBorelCECartan RelativeBorelPositiveCochains
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule
attribute [local instance] RelativeBorelCECartan.relativeExteriorRing RelativeBorelCECartan.relativeExteriorLie
attribute [local instance] RelativeBorelCECartan.coefficientRing RelativeBorelCECartan.coefficientLie

abbrev positiveWeight (μ : Wt) (N : CategoryO.{u,u,u} K L H (nPos H Δ)) (n : ℕ) :=
  LieModule.weightSpace (VermaExtPositiveCohomology.Cohomology H Δ n ((fromO H Δ).obj N))
    (restrictWeight H Δ μ)

theorem cohomology_of_ext_zero (μ : Wt) (N : CategoryO.{u,u,u} K L H (nPos H Δ)) (n : ℕ)
    (h : Subsingleton (Ext (V μ) N n)) : Subsingleton (positiveWeight H Δ μ N n) :=
  (VermaExtPositiveCohomology.extEquiv H Δ μ N n).symm.injective.subsingleton

theorem cohomology_above_distance (μ ν : Wt) (n : ℕ) (hn : distance H Δ μ ν < n) :
    Subsingleton (positiveWeight H Δ μ (V ν) n) ∧ Subsingleton (positiveWeight H Δ μ (S ν) n) := by
  obtain ⟨hv,hs⟩ := vanish_above_distance H Δ μ ν n hn
  exact ⟨cohomology_of_ext_zero H Δ μ _ _ hv, cohomology_of_ext_zero H Δ μ _ _ hs⟩

theorem cohomology_unlinked (μ ν : Wt) (h : ¬ StrongLinkage H Δ μ ν) (n : ℕ) :
    Subsingleton (positiveWeight H Δ μ (V ν) n) ∧ Subsingleton (positiveWeight H Δ μ (S ν) n) := by
  obtain ⟨hv,hs⟩ := vanish_of_unlinked H Δ μ ν h n
  exact ⟨cohomology_of_ext_zero H Δ μ _ _ hv, cohomology_of_ext_zero H Δ μ _ _ hs⟩

end BGG.StrongLinkageDistance
