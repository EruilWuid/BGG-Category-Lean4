import BGG.Verma.WeakBGGAugmentation

noncomputable section
namespace BGG.Verma.WeakBGGExteriorOne
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling WeakBGGBoundaryOne
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "Q" => BGG.Lie.BorelQuotient.Space H Δ
local notation "E" => WeakBGGTerms.Fiber H Δ 1
local notation "UB" => UniversalEnvelopingAlgebra K (bPos H Δ)
attribute [local instance] WeakBGGBoundaryOne.quotientModule WeakBGGBoundaryOne.quotientTower
  WeakBGGTerms.borelModule WeakBGGTerms.borelTower WeakBGGAugmentation.trivialModule

theorem oneEquiv_lie (x : bPos H Δ) (v : E) :
    exteriorPower.oneEquiv K Q ⁅x,v⁆ = ⁅x, exteriorPower.oneEquiv K Q v⁆ := by
  classical
  have h (w : Fin 1 → Q) :
      exteriorPower.oneEquiv K Q ⁅x,exteriorPower.ιMulti K 1 w⁆ =
        ⁅x,exteriorPower.oneEquiv K Q (exteriorPower.ιMulti K 1 w)⁆ := by
    simp [ExteriorPowerAction.lie_wedge, exteriorPower.oneEquiv_ιMulti, Fin.sum_univ_one]
  have hv : exteriorPower.ιMulti K 1 (fun _ => exteriorPower.oneEquiv K Q v) = v :=
    (exteriorPower.oneEquiv K Q).injective (exteriorPower.oneEquiv_ιMulti _)
  exact hv ▸ h (fun _ => exteriorPower.oneEquiv K Q v)

def fiberOne : E →ₗ[UB] Q :=
  Induction.linearOfIota (exteriorPower.oneEquiv K Q).toLinearMap (by
    intro x v
    change exteriorPower.oneEquiv K Q
      ((envelopingModule (LieModule.toEnd K (bPos H Δ) E)).smul _ v) =
      (envelopingModule (LieModule.toEnd K (bPos H Δ) Q)).smul _ _
    rw [envelopingModule_ι_smul, envelopingModule_ι_smul]
    exact oneEquiv_lie H Δ x v)

def differential : WeakBGGTerms.Term H Δ 1 →ₗ[UniversalEnvelopingAlgebra K L] Space H Δ 0 :=
  (boundary H Δ).comp (Induction.map _ (fiberOne H Δ))

theorem exact_differential : LinearMap.range (differential H Δ) =
    LinearMap.ker (WeakBGGAugmentation.augmentation H Δ) := by
  rw [← WeakBGGAugmentation.range_boundary_eq_ker]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := Induction.map_surjective (PBW.envelopingMap (bPos H Δ).incl)
      (fiberOne H Δ) (exteriorPower.oneEquiv K Q).surjective v
    exact ⟨w, congrArg (boundary H Δ) hw⟩

end BGG.Verma.WeakBGGExteriorOne
