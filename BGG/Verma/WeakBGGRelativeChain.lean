import BGG.Verma.WeakBGGRelativeBoundary
import BGG.Verma.WeakBGGExteriorZero

noncomputable section
namespace BGG.Verma.WeakBGGRelativeChain
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular CEAugmentation
open WeakBGGRelativeProjection WeakBGGRelativeBoundary
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] WeakBGGTerms.borelModule WeakBGGTerms.borelTower
  WeakBGGAugmentation.trivialModule
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Q" => BGG.Lie.BorelQuotient.Space H Δ

def chain : ChainComplex (ModuleCat U) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of U (WeakBGGTerms.Term H Δ n))
    (fun n => ModuleCat.ofHom (differential H Δ n))
    (fun n => ModuleCat.hom_ext (squared H Δ n))

@[simp] theorem chain_d (n : ℕ) :
    (chain H Δ).d (n+1) n = ModuleCat.ofHom (differential H Δ n) :=
  by simp [chain, ChainComplex.of.d]

theorem zero_generator (v : Fin 0 → L) :
    WeakBGGExteriorZero.termZeroEquiv H Δ
      (projection H Δ 0 ((1 : U) ⊗ₜ[K] exteriorPower.ιMulti K 0 v)) = generator H Δ 0 := by
  letI := CharacterQuotient.characterModule (borelCharacter H Δ 0)
  change inducedBorelEquiv H Δ 0 (Induction.tensor _ 1
    (exteriorPower.zeroEquiv K Q (exteriorQuotient H Δ 0 (exteriorPower.ιMulti K 0 v)))) = _
  rw [exteriorQuotient, exteriorPower.map_apply_ιMulti, exteriorPower.zeroEquiv_ιMulti]
  exact inducedBorelEquiv_generator H Δ 0

theorem differential_zero : differential H Δ 0 = WeakBGGExteriorZero.differential H Δ := by
  apply Induction.hom_ext
  intro w
  obtain ⟨x, hx⟩ := (bPos H Δ).toSubmodule.mkQ_surjective (exteriorPower.oneEquiv K Q w)
  let v : Fin 1 → L := fun _ => x
  have hw : exteriorQuotient H Δ 1 (exteriorPower.ιMulti K 1 v) = w := by
    apply (exteriorPower.oneEquiv K Q).injective
    rw [exteriorQuotient, exteriorPower.map_apply_ιMulti, exteriorPower.oneEquiv_ιMulti]; exact hx
  rw [← hw, ← projection_tmul, intertwines, projectedD_apply]
  apply (WeakBGGExteriorZero.termZeroEquiv H Δ).injective
  change WeakBGGExteriorZero.termZeroEquiv H Δ
    (projection H Δ 0 (freeComplexD 0 ((1 : U) ⊗ₜ[K] exteriorPower.ιMulti K 1 v))) =
    WeakBGGExteriorZero.termZeroEquiv H Δ ((WeakBGGExteriorZero.termZeroEquiv H Δ).symm _)
  rw [LinearEquiv.apply_symm_apply]
  simp only [freeComplexD_tmul, freeComplexBracket, LinearMap.zero_apply, TensorProduct.tmul_zero,
    add_zero, one_smul, freeActionWedge_ιMulti, Fin.sum_univ_one, Fin.val_zero, pow_zero]
  rw [Fin.sum_univ_succ]; simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero, pow_zero, one_zsmul]
  let z := exteriorPower.ιMulti K 0 ((0 : Fin 1).removeNth v)
  have ht : (UniversalEnvelopingAlgebra.ι K (v 0)) ⊗ₜ[K] z =
      UniversalEnvelopingAlgebra.ι K (v 0) • ((1 : U) ⊗ₜ[K] z) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ht, map_smul, map_smul, zero_generator]
  change _ = (1 : U) • WeakBGGBoundaryOne.fiberMap H Δ
    (exteriorPower.oneEquiv K Q (exteriorQuotient H Δ 1 (exteriorPower.ιMulti K 1 v)))
  rw [one_smul, exteriorQuotient, exteriorPower.map_apply_ιMulti, exteriorPower.oneEquiv_ιMulti]
  rfl

theorem exact_at_zero : LinearMap.range (differential H Δ 0) =
    LinearMap.ker (WeakBGGExteriorZero.augmentation H Δ) := by
  rw [differential_zero, WeakBGGExteriorZero.exact_at_termZero]

end BGG.Verma.WeakBGGRelativeChain
