import BGG.Weight.WeylGraphCharacteristicEquiv
import BGG.Weight.WeylCoinvariantBasis
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Specializing the scalar polynomial copy of the actual Weyl graph algebra. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped TensorProduct

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "S" => ordinaryInvariants H Δ
local notation "G" => weylGraphAlgebra H Δ
local notation "I" => invariantAugmentationIdeal H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 46000

/-- Evaluation at the origin in the scalar polynomial copy. -/
def polynomialAugmentation : A →ₐ[K] K := MvPolynomial.aeval (fun _ : Δ.support => (0:K))

theorem polynomialAugmentation_surjective : Function.Surjective (polynomialAugmentation H Δ) :=
  fun r => ⟨algebraMap K A r,(polynomialAugmentation H Δ).commutes r⟩

/-- The ideal of all polynomials vanishing at the origin in the scalar polynomial copy. -/
def polynomialAugmentationIdeal : Ideal A := RingHom.ker (polynomialAugmentation H Δ).toRingHom

local notation "J" => polynomialAugmentationIdeal H Δ

/-- The full polynomial origin gives the ground field as its residue algebra. -/
def polynomialResidueEquiv : (A ⧸ J) ≃ₐ[K] K :=
  Ideal.quotientKerAlgEquivOfSurjective (polynomialAugmentation_surjective H Δ)

/-- The two origin evaluations agree on the invariant polynomials. -/
def residueEquivOverInvariants : (A ⧸ J) ≃ₐ[S] (S ⧸ I) where
  __ := (polynomialResidueEquiv H Δ).toRingEquiv.trans (invariantResidueEquiv H Δ).symm.toRingEquiv
  commutes' s := by
    apply (invariantResidueEquiv H Δ).injective
    change invariantResidueEquiv H Δ ((invariantResidueEquiv H Δ).symm
      (polynomialResidueEquiv H Δ (Ideal.Quotient.mk J s.val))) =
      invariantResidueEquiv H Δ (Ideal.Quotient.mk I s)
    rw [AlgEquiv.apply_symm_apply]
    have hp : polynomialResidueEquiv H Δ (Ideal.Quotient.mk J s.val) = polynomialAugmentation H Δ s.val :=
      Ideal.quotientKerAlgEquivOfSurjective_mk (polynomialAugmentation_surjective H Δ) s.val
    have hi : invariantResidueEquiv H Δ (Ideal.Quotient.mk I s) = invariantAugmentation H Δ s :=
      Ideal.quotientKerAlgEquivOfSurjective_mk (invariantAugmentation_surjective H Δ) s
    exact hp.trans hi.symm

/-- Extend the origin ideal along the scalar polynomial action on the Weyl graph algebra. -/
def graphSpecializationIdeal : Ideal G := (J).map (algebraMap A G)

/-- Specializing the Weyl graph algebra at the scalar origin gives the actual coinvariant algebra. -/
def graphSpecializationEquiv : (G ⧸ graphSpecializationIdeal H Δ) ≃ₐ[K] CoinvariantAlgebra H Δ := by
  let e := graphCharacteristicEquiv H Δ
  let B := A ⊗[S] A
  let e₀ : (G ⧸ graphSpecializationIdeal H Δ) ≃ₐ[A] (B ⧸ (J).map (algebraMap A B)) :=
    Ideal.quotientEquivAlg _ _ e.symm (by
      rw [graphSpecializationIdeal,Ideal.map_map]
      have h : (e.symm : G →+* B).comp (algebraMap A G) = algebraMap A B := by
        apply RingHom.ext
        intro r
        exact e.symm.commutes r
      rw [h])
  let e₁ := (Algebra.TensorProduct.quotientTensorEquiv (R := S) A A A J).symm
  let e₂ := Algebra.TensorProduct.congr (residueEquivOverInvariants H Δ) (AlgEquiv.refl : A ≃ₐ[S] A)
  exact (e₀.restrictScalars K).trans ((e₁.restrictScalars K).trans
    ((e₂.restrictScalars K).trans (coinvariantTensorEquiv H Δ)))

end BGG.Center.WeylReflectionPolynomial
