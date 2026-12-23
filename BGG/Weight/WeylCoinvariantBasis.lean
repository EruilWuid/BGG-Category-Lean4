import BGG.Weight.WeylSchubertBasis
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The actual Weyl coinvariant algebra and a basis given by the polynomial representatives. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical TensorProduct

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "R" => ordinaryInvariants H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
attribute [local instance] finiteWeyl fintypeWeyl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 330000

/-- Evaluate a Weyl invariant at the origin of the genuine polynomial reflection representation. -/
def invariantAugmentation : R →ₐ[K] K :=
  (MvPolynomial.aeval (fun _ : Δ.support => (0:K))).comp (Subalgebra.val R)

theorem invariantAugmentation_surjective : Function.Surjective (invariantAugmentation H Δ) := by
  intro k
  refine ⟨algebraMap K R k,?_⟩
  exact (invariantAugmentation H Δ).commutes k

/-- The ideal of Weyl invariants with zero constant term. -/
def invariantAugmentationIdeal : Ideal R := RingHom.ker (invariantAugmentation H Δ).toRingHom

local notation "I" => invariantAugmentationIdeal H Δ
local notation "B" => R ⧸ I

/-- The invariant augmentation quotient is the actual coefficient field. -/
def invariantResidueEquiv : B ≃ₐ[K] K :=
  Ideal.quotientKerAlgEquivOfSurjective (invariantAugmentation_surjective H Δ)

/-- Extend the invariant augmentation ideal to the full polynomial algebra. -/
def coinvariantIdeal : Ideal A := (I).map (algebraMap R A)

/-- The actual Weyl coinvariant algebra of the polynomial reflection representation. -/
abbrev CoinvariantAlgebra := A ⧸ coinvariantIdeal H Δ

/-- Specializing the invariants agrees with quotienting the full polynomial algebra by the extended ideal. -/
def coinvariantTensorEquiv : (B ⊗[R] A) ≃ₐ[K] CoinvariantAlgebra H Δ :=
  ((Algebra.TensorProduct.comm R B A).restrictScalars K).trans
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).restrictScalars K).symm

theorem coinvariantTensorEquiv_tmul_one (p : A) :
    coinvariantTensorEquiv H Δ ((1:B) ⊗ₜ[R] p) = Ideal.Quotient.mk (coinvariantIdeal H Δ) p := by
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I
  apply e.injective
  rw [show e (Ideal.Quotient.mk (coinvariantIdeal H Δ) p) = p ⊗ₜ[R] (1:B) from
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk A I p]
  change e (e.symm (p ⊗ₜ[R] (1:B))) = _
  exact e.apply_symm_apply _

/-- Use the invariant basis after specializing its coefficient ring to the ground field. -/
private def tensorCoordinates : (B ⊗[R] A) ≃ₗ[K] W → K :=
  (((schubertBasis H Δ).baseChange B).equivFun.restrictScalars K).trans
    (LinearEquiv.piCongrRight (fun _ : W => (invariantResidueEquiv H Δ).toLinearEquiv))

/-- The polynomial representatives give a basis of the actual coinvariant quotient. -/
def coinvariantBasis : Basis W K (CoinvariantAlgebra H Δ) :=
  (Basis.ofEquivFun (tensorCoordinates H Δ)).map (coinvariantTensorEquiv H Δ).toLinearEquiv

theorem coinvariantBasis_apply (w : W) :
    coinvariantBasis H Δ w = Ideal.Quotient.mk (coinvariantIdeal H Δ) (schubertPolynomial H Δ w) := by
  let b := (schubertBasis H Δ).baseChange B
  let e := tensorCoordinates H Δ
  let δ : W → K := Pi.single w 1
  have hb : e (b w) = δ := by
    ext v
    change invariantResidueEquiv H Δ (b.equivFun (b w) v) = δ v
    rw [Basis.equivFun_self]
    by_cases h : v = w
    · subst v
      simp [δ]
    · have hn : w ≠ v := Ne.symm h
      simp [δ,h,hn]
  have he : (Basis.ofEquivFun e) w = b w := by
    apply e.injective
    rw [show (Basis.ofEquivFun e) w = e.symm δ from congrFun (Basis.coe_ofEquivFun e) w,
      LinearEquiv.apply_symm_apply,hb]
  change (coinvariantTensorEquiv H Δ) ((Basis.ofEquivFun e) w) = _
  rw [he,show b w = (1:B) ⊗ₜ[R] schubertBasis H Δ w from Basis.baseChange_apply B _ w,
    coinvariantTensorEquiv_tmul_one,schubertBasis_apply]

/-- The dimension of the actual coinvariant quotient is the order of the Weyl group. -/
theorem coinvariant_finrank : Module.finrank K (CoinvariantAlgebra H Δ) = Nat.card W := by
  rw [Nat.card_eq_fintype_card]
  exact Module.finrank_eq_card_basis (coinvariantBasis H Δ)

end BGG.Center.WeylReflectionPolynomial
