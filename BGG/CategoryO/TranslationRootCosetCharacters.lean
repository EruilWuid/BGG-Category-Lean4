import BGG.CategoryO.TranslationCharacters
import BGG.CategoryO.TranslationRootCosetSurvival

/-! Verma character coefficients for arbitrary compatible orbit weights. -/

noncomputable section

namespace BGG.TranslationRootCosetCharacters

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO
open TranslationFunctors TranslationVermaFiltration TranslationIntegralEquivalence TranslationCharacters
open TranslationRootCosetFacet TranslationRootCosetSurvival Weight.RationalIntegralSubsystem
open Verma.FiniteSimpleRationalNorm
open scoped Classical BigOperators

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "ρ" => Center.rho H Δ

set_option maxHeartbeats 3100000

/-- Any finite expression by actual source Verma characters is transported termwise
to the target simple's character at a surviving label. -/
theorem simple_character_eq_sum {I : Type*} [Fintype I] (B : (rationalPairing H).Base)
    (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C) (x : W)
    (hx : MaximalInFiber H Δ lam mu x) (w : I → W) (a : I → ℤ)
    (he : simpleCharacterBasis H Δ (Center.dotAction H Δ x.val lam) =
      ∑ i, a i • vermaCharacterBasis H Δ (Center.dotAction H Δ (w i).val lam)) :
    simpleCharacterBasis H Δ (Center.dotAction H Δ x.val mu) =
      ∑ i, a i • vermaCharacterBasis H Δ (Center.dotAction H Δ (w i).val mu) := by
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let J := centralCategoryToO H Δ ψ
  let hr := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T := translation H Δ lam mu h
  letI : T.IsLeftAdjoint := (TranslationAdjunction.adjunction H Δ lam mu h hr).isLeftAdjoint
  letI : T.IsRightAdjoint := (TranslationAdjunction.adjunction H Δ mu lam hr h).isRightAdjoint
  obtain ⟨φ,hBlock⟩ := exists_block_characterMap H Δ χ ψ T
  have hVerma (v : W) : φ (vermaCharacterBasis H Δ (Center.dotAction H Δ v.val lam)) =
      vermaCharacterBasis H Δ (Center.dotAction H Δ v.val mu) := by
    let V := blockVerma H Δ χ (Center.dotAction H Δ v.val lam)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v lam))
    obtain ⟨e⟩ := TranslationRootCosetVerma.translated_verma H Δ B lam mu h C hf v
    have hv := (hBlock V).trans (objCharacter_eq_of_iso H Δ (J.mapIso e))
    simpa only [V,J,χ,ψ,objCharacter_blockVerma] using hv
  obtain ⟨e⟩ := survives H Δ B lam mu h C hf x hx
  have hSimple : φ (simpleCharacterBasis H Δ (Center.dotAction H Δ x.val lam)) =
      simpleCharacterBasis H Δ (Center.dotAction H Δ x.val mu) := by
    have hv := (hBlock (orbitSimple H Δ lam x)).trans (objCharacter_eq_of_iso H Δ (J.mapIso e))
    simpa only [J,χ,ψ,objCharacter_orbitSimple] using hv
  have hsum := congrArg φ he
  rwa [hSimple,map_sum,Finset.sum_congr rfl (fun i _ => by rw [map_zsmul,hVerma])] at hsum

/-- The target coefficient is the sum of the source coefficients in its translated weight fiber.
The index set can use distinct source weights even when the source is singular. -/
theorem simple_coordinate_eq_fiber_sum {I : Type*} [Fintype I] (B : (rationalPairing H).Base)
    (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C) (x : W)
    (hx : MaximalInFiber H Δ lam mu x) (w : I → W) (a : I → ℤ)
    (he : simpleCharacterBasis H Δ (Center.dotAction H Δ x.val lam) =
      ∑ i, a i • vermaCharacterBasis H Δ (Center.dotAction H Δ (w i).val lam))
    (ν : H →ₗ[K] K) :
    (vermaCharacterBasis H Δ).repr (simpleCharacterBasis H Δ (Center.dotAction H Δ x.val mu)) ν =
      ∑ i ∈ Finset.univ with Center.dotAction H Δ (w i).val mu = ν, a i := by
  rw [simple_character_eq_sum H Δ B lam mu h C hf x hx w a he]
  change (vermaCharacterBasis H Δ).coord ν _ = _
  rw [map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  by_cases hv : Center.dotAction H Δ (w i).val mu = ν
  · simp [hv]
  · simp [hv]

end BGG.TranslationRootCosetCharacters

