import BGG.Verma.WeakBGGTerms
import BGG.Lie.CEFreeCartanOperators

noncomputable section
namespace BGG.Verma.WeakBGGRelativeProjection
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling BGG.CEAugmentation
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] WeakBGGTerms.borelModule WeakBGGTerms.borelTower
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L

def exteriorQuotient (n : ℕ) : (⋀[K]^n L) →ₗ[K] WeakBGGTerms.Fiber H Δ n :=
  exteriorPower.map n (BGG.Lie.BorelQuotient.quotientMap H Δ)

def projection (n : ℕ) : (U ⊗[K] (⋀[K]^n L)) →ₗ[U] WeakBGGTerms.Term H Δ n :=
  (Induction.relations (V := WeakBGGTerms.Fiber H Δ n) (PBW.envelopingMap (bPos H Δ).incl)).mkQ.comp
    (TensorProduct.AlgebraTensorModule.map LinearMap.id (exteriorQuotient H Δ n))

@[simp] theorem projection_tmul (n : ℕ) (u : U) (w : ⋀[K]^n L) :
    projection H Δ n (u ⊗ₜ[K] w) =
      Induction.tensor _ u (exteriorQuotient H Δ n w) := rfl

theorem projection_surjective (n : ℕ) : Function.Surjective (projection H Δ n) := by
  intro x
  obtain ⟨t, rfl⟩ := (Induction.relations (V := WeakBGGTerms.Fiber H Δ n)
    (PBW.envelopingMap (bPos H Δ).incl)).mkQ_surjective x
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul u w =>
    obtain ⟨v, rfl⟩ := exteriorPower.map_surjective (n := n)
      ((bPos H Δ).toSubmodule.mkQ_surjective) w
    exact ⟨u ⊗ₜ[K] v, rfl⟩
  | add t s ht hs =>
    obtain ⟨a, ha⟩ := ht
    obtain ⟨b, hb⟩ := hs
    exact ⟨a+b, by rw [map_add, ha, hb, map_add]⟩

theorem exteriorQuotient_lie (n : ℕ) (b : bPos H Δ) (w : ⋀[K]^n L) :
    exteriorQuotient H Δ n ⁅(b : L),w⁆ = ⁅b, exteriorQuotient H Δ n w⁆ := by
  classical
  let q := BGG.Lie.BorelQuotient.quotientMap H Δ
  have he : (exteriorQuotient H Δ n).comp (LieModule.toEnd K L (⋀[K]^n L) (b : L)) =
      (LieModule.toEnd K (bPos H Δ) (WeakBGGTerms.Fiber H Δ n) b).comp (exteriorQuotient H Δ n) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change exteriorPower.map n q ⁅(b : L),exteriorPower.ιMulti K n v⁆ =
      ⁅b,exteriorPower.map n q (exteriorPower.ιMulti K n v)⁆
    rw [exteriorPower.map_apply_ιMulti, ExteriorPowerAction.lie_wedge, ExteriorPowerAction.lie_wedge, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simp [q, BGG.Lie.BorelQuotient.quotientMap_lie]
    · simp [Function.comp_apply, hj]
  exact DFunLike.congr_fun he w

theorem exteriorQuotient_prepend (n : ℕ) (b : bPos H Δ) (w : ⋀[K]^n L) :
    exteriorQuotient H Δ (n+1) (wedgePrepend n (b : L) w) = 0 := by
  have he : (exteriorQuotient H Δ (n+1)).comp (wedgePrepend n (b : L)) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change exteriorPower.map (n+1) _ (wedgePrepend n (b : L) (exteriorPower.ιMulti K n v)) = 0
    have hw : wedgePrepend n (b : L) (exteriorPower.ιMulti K n v) =
        exteriorPower.ιMulti K (n+1) (Matrix.vecCons (b : L) v) := by simp [wedgePrepend]
    rw [hw, exteriorPower.map_apply_ιMulti]
    apply AlternatingMap.map_coord_zero _ 0
    exact BGG.Lie.BorelQuotient.quotientMap_borel H Δ b
  exact DFunLike.congr_fun he w

theorem projection_E (n : ℕ) (b : bPos H Δ) :
    ((projection H Δ (n+1)).restrictScalars K).comp (freeCartanE n (b : L)) = 0 := by
  apply TensorProduct.ext'
  intro u w
  change projection H Δ (n+1) (freeCartanE n (b : L) (u ⊗ₜ[K] w)) = 0
  rw [freeCartanE_tmul, projection_tmul, exteriorQuotient_prepend]
  simp [Induction.tensor]

theorem projection_Q (n : ℕ) (b : bPos H Δ) :
    ((projection H Δ n).restrictScalars K).comp (freeCartanQ n (b : L)) = 0 := by
  apply TensorProduct.ext'
  intro u w
  change projection H Δ n (freeCartanQ n (b : L) (u ⊗ₜ[K] w)) = 0
  rw [freeCartanQ_tmul, map_sub, projection_tmul, projection_tmul, exteriorQuotient_lie]
  apply sub_eq_zero.mpr
  have hb := Induction.tensor_balance (PBW.envelopingMap (bPos H Δ).incl) u
    (UniversalEnvelopingAlgebra.ι K b) (exteriorQuotient H Δ n w)
  rw [PBW.envelopingMap_iota] at hb
  exact hb.trans (congrArg (Induction.tensor _ u)
    (envelopingModule_ι_smul (LieModule.toEnd K (bPos H Δ) (WeakBGGTerms.Fiber H Δ n)) b _))

end BGG.Verma.WeakBGGRelativeProjection
