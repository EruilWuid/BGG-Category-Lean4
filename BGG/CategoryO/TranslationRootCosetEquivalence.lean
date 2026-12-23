import BGG.CategoryO.TranslationRootCosetVerma
import BGG.CategoryO.TranslationIntegralEquivalence

/-! Translation on actual simples and same-facet equivalence for compatible weights. -/

noncomputable section

namespace BGG.TranslationRootCosetEquivalence

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO TranslationFunctors TranslationIntegralEquivalence TranslationRootCosetFacet
open Weight.RationalIntegralSubsystem Verma.FiniteSimpleRationalNorm
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
open scoped ModuleCat.Algebra

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "P" => rationalPairing H
local notation "ρ" => Center.rho H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "U" => UniversalEnvelopingAlgebra K L

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- In a relative closed face, an actual orbit simple translates to zero or the corresponding simple. -/
theorem isZero_or_simple (B : (P).Base) (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C) (w : W) :
    let T := translation H Δ lam mu h
    let J := centralCategoryToO H Δ (Center.centralCharacter H Δ mu)
    IsZero (J.obj (T.obj (orbitSimple H Δ lam w))) ∨
      Nonempty (J.obj (T.obj (orbitSimple H Δ lam w)) ≅
        NativeVermaExtensions.simpleObj H Δ (Center.dotAction H Δ w.val mu)) :=
  TranslationSimple.isZero_or_simple_of_verma_iso H Δ lam mu h w
    (TranslationRootCosetVerma.translated_verma H Δ B lam mu h C hf w)

/-- Matching relative face conditions in both directions imply nonzero simple translation. -/
theorem simple_iso (B : (P).Base) (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) (h' : Center.IntegralWeight H Δ (lam-mu))
    (C : (system H (lam+ρ)).Base) (D : (system H (mu+ρ)).Base)
    (hf : InFace H Δ lam mu C) (hr : InFace H Δ mu lam D) (w : W) :
    Nonempty ((translation H Δ lam mu h).obj (orbitSimple H Δ lam w) ≅ orbitSimple H Δ mu w) :=
  TranslationSameFacet.simple_iso_of_verma_iso H Δ lam mu h h' w
    (TranslationRootCosetVerma.translated_verma H Δ B lam mu h C hf w)
    (TranslationRootCosetVerma.translated_verma H Δ B mu lam h' D hr w)

/-- The forward and reverse functors give an equivalence on the full central-character
categories whenever the two relative face conditions hold. -/
def equivalence (B : (P).Base) (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) (h' : Center.IntegralWeight H Δ (lam-mu))
    (C : (system H (lam+ρ)).Base) (D : (system H (mu+ρ)).Base)
    (hf : InFace H Δ lam mu C) (hr : InFace H Δ mu lam D) :
    CentralCategory H Δ (Center.centralCharacter H Δ lam) ≌
      CentralCategory H Δ (Center.centralCharacter H Δ mu) :=
  equivalence_of_simple_module H Δ lam mu h h'
    (translation_simple_module_of_orbitIso H Δ lam mu h (simple_iso H Δ B lam mu h h' C D hf hr))
    (translation_simple_module_of_orbitIso H Δ mu lam h' (simple_iso H Δ B mu lam h' h D C hr hf))

end BGG.TranslationRootCosetEquivalence