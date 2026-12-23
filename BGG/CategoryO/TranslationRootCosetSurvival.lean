import BGG.CategoryO.TranslationRootCosetEquivalence
import BGG.CategoryO.TranslationWallSurvival

/-! The survival criterion for actual simple modules at an arbitrary relative face. -/

noncomputable section

namespace BGG.TranslationRootCosetSurvival

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open TranslationFunctors TranslationIntegralEquivalence TranslationRootCosetFacet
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

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

/-- A source label is maximal in its fiber when no distinct strongly linked lower
source weight has the same translated highest weight. -/
def MaximalInFiber (lam mu : H →ₗ[K] K) (w : W) : Prop :=
  ∀ v : W, Verma.StrongLinkage H Δ (Center.dotAction H Δ v.val lam) (Center.dotAction H Δ w.val lam) →
    Center.dotAction H Δ v.val mu = Center.dotAction H Δ w.val mu →
    Center.dotAction H Δ v.val lam = Center.dotAction H Δ w.val lam

/-- A fiber-maximal source translates to the actual corresponding simple. -/
theorem survives (B : (P).Base) (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C) (w : W)
    (hw : MaximalInFiber H Δ lam mu w) :
    Nonempty ((translation H Δ lam mu h).obj (orbitSimple H Δ lam w) ≅ orbitSimple H Δ mu w) :=
  TranslationWallSurvival.survives_of_linkage_maximal H Δ lam mu h w
    (TranslationRootCosetVerma.translated_verma H Δ B lam mu h C hf) hw

/-- Survival is exactly maximality in the actual strong-linkage fiber. -/
theorem nonzero_iff (B : (P).Base) (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C) (w : W) :
    ¬ IsZero ((translation H Δ lam mu h).obj (orbitSimple H Δ lam w)) ↔ MaximalInFiber H Δ lam mu w := by
  constructor
  · intro hnonzero v hlink he
    by_contra hne
    exact hnonzero (TranslationWallVanish.isZero_of_collapsed_linkage H Δ lam mu h w v hne hlink he
      (TranslationRootCosetVerma.translated_verma H Δ B lam mu h C hf))
  · intro hmax hz
    obtain ⟨e⟩ := survives H Δ B lam mu h C hf w hmax
    have hz' : IsZero (orbitSimple H Δ mu w) := hz.of_iso e.symm
    let ν := Center.dotAction H Δ w.val mu
    have he := congrArg (fun f => f.hom.hom) ((IsZero.iff_id_eq_zero (orbitSimple H Δ mu w)).mp hz')
    exact Verma.simpleGenerator_ne_zero H Δ ν (DFunLike.congr_fun he (Verma.simpleGenerator H Δ ν))

end BGG.TranslationRootCosetSurvival