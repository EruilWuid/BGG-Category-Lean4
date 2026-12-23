import BGG.CategoryO.RelativeBorelFreeCE
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! The transported negative enveloping action and its Cartan derivation in the upper Borel. -/

noncomputable section

namespace BGG.RelativeBorel

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular Enveloping.NegativeCartan
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "Uᵇ" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "θ" => Chevalley.nilradicalEquiv H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

/-- Transport the negative nilradical to the positive nilradical and include it in the Borel. -/
def negativeToBorel : nNeg H Δ →ₗ⁅K⁆ bPos H Δ :=
  (BorelFlag.positiveInclusion H Δ).comp (θ).symm.toLieHom

/-- The corresponding actual algebra map on enveloping algebras. -/
def negativeEnvelopingMap : U₋ →ₐ[K] Uᵇ := PBW.envelopingMap (negativeToBorel H Δ)

theorem negativeEnvelopingMap_iota (x : nNeg H Δ) :
    negativeEnvelopingMap H Δ (UniversalEnvelopingAlgebra.ι K x) =
      UniversalEnvelopingAlgebra.ι K (BorelFlag.positiveInclusion H Δ ((θ).symm x)) :=
  PBW.envelopingMap_iota _ _

/-- Cartan commutation after signed transpose is the negative of the original derivation. -/
theorem cartan_commutator (h : H) (a : U₋) :
    ⁅UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h),
      negativeEnvelopingMap H Δ a⁆ =
    -negativeEnvelopingMap H Δ (operator H Δ h a) := by
  induction a using BGG.enveloping_induction with
  | hscalar r =>
    have hD : operator H Δ h (algebraMap K U₋ r) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one,map_smul,operator_one,smul_zero]
    rw [hD,map_zero,neg_zero,AlgHom.commutes,Ring.lie_def]
    exact sub_eq_zero.mpr (Algebra.commutes r _).symm
  | hlie x =>
    rw [negativeEnvelopingMap_iota,← LieHom.map_lie,cartan_positive_lie,
      CENegativeCartan.enveloping_operator_iota,negativeEnvelopingMap_iota]
    have he : nilradicalOperator H Δ h ((θ).symm x) =
        -(θ).symm (CENegativeCartan.nilradicalOperator H Δ h x) := by
      apply (θ).injective
      change (θ) (nilradicalOperator H Δ h ((θ).symm x)) =
        (θ) (-(θ).symm (CENegativeCartan.nilradicalOperator H Δ h x))
      rw [signed_operator, (θ).apply_symm_apply, map_neg, (θ).apply_symm_apply]
    rw [he,map_neg,map_neg]
  | hadd a b ha hb =>
    rw [map_add,lie_add,ha,hb,map_add,map_add,neg_add]
  | hmul a b ha hb =>
    let c := UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h)
    let f := negativeEnvelopingMap H Δ
    have hderiv : ⁅c,f a*f b⁆ = ⁅c,f a⁆*f b+f a*⁅c,f b⁆ := by
      simp only [Ring.lie_def]
      noncomm_ring
    change ⁅c,f (a*b)⁆ = -f (operator H Δ h (a*b))
    rw [map_mul,hderiv,ha,hb,operator_mul,map_add,map_mul,map_mul,neg_add,neg_mul,mul_neg]

/-- Pull an upper-Borel module back to the negative algebra through the signed transpose. -/
abbrev negativeRestriction : ModuleCat.{u} Uᵇ ⥤ ModuleCat.{u} U₋ :=
  ModuleCat.restrictScalars (negativeEnvelopingMap H Δ).toRingHom

/-- The canonical scalar actions agree under this pullback. -/
def negativeRestrictionScalars (X : ModuleCat.{u} Uᵇ) : (negativeRestriction H Δ).obj X ≃ₗ[K] X where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    let m : X := x
    change negativeEnvelopingMap H Δ (algebraMap K U₋ r) • m = algebraMap K Uᵇ r • m
    rw [AlgHom.commutes]

end BGG.RelativeBorel