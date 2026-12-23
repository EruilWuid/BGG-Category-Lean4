import BGG.CategoryO.TranslationDuality
import BGG.CategoryO.TranslationIntegralFacet

/-! Translation of actual restricted-dual Verma modules in the integral closed-face case. -/

noncomputable section

namespace BGG.TranslationDualVerma

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open Weight.RationalWeylDistance Weight.RationalWeylInvariantForm Verma.FiniteSimpleRationalNorm
open BGG.CategoryO TranslationFunctors TranslationVermaFiltration
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)

/-- The actual restricted dual of an orbit Verma, bundled in its central block. -/
def dualVerma (lam : H →ₗ[K] K) (w : (rootSystem H).weylGroup) :
    CentralCategory H Δ (Center.centralCharacter H Δ lam) :=
  (CentralDuality.blockFunctor H Δ τ hτ (Center.centralCharacter H Δ lam)).obj
    (Opposite.op (blockVerma H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ w.val lam)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))))

/-- Humphreys 7.6 for dual Vermas under the actual integral closed-face hypothesis. -/
theorem translated_dual_verma (B : (rationalPairing H).Base) (lam mu : H →ₗ[K] K)
    (hl : Center.IntegralWeight H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) B (TranslationIntegralFacet.shifted H Δ lam hl)
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (w : (rootSystem H).weylGroup) :
    Nonempty ((translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)).obj
      (dualVerma H Δ τ hτ lam w) ≅ dualVerma H Δ τ hτ mu w) := by
  let h := Center.integralWeight_sub H Δ hm hl
  let A := blockVerma H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ w.val lam)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
  obtain ⟨e⟩ := TranslationIntegralFacet.translated_verma H Δ B lam mu hl hm hf w
  exact ⟨(TranslationDuality.translationDualIso H Δ τ hτ lam mu h).app (Opposite.op A) ≪≫
    (CentralDuality.blockFunctor H Δ τ hτ (Center.centralCharacter H Δ mu)).mapIso e.symm.op⟩

end BGG.TranslationDualVerma
