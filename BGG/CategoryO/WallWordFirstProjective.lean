import BGG.CategoryO.TranslationWallWord
import BGG.CategoryO.TranslationRootCosetDominant
import BGG.CategoryO.TranslationReverseProjective
import BGG.Verma.ShiftedDominantEmbeddings
import BGG.Lie.FiniteRepresentationSemisimple

/-! The first wall crossing of the dominant Verma is the adjacent actual projective cover. -/

noncomputable section

namespace BGG.TranslationWallWord

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO TranslationFunctors TranslationVermaFiltration TranslationCharacters Weight
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K)

local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "ρ" => Center.rho H Δ
local notation "χ" => Center.centralCharacter H Δ lam
local notation "J" => centralCategoryToO H Δ (Center.centralCharacter H Δ lam)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

/-- Dominance of the shifted weight implies the book's shifted dominance criterion. -/
theorem shiftedDominant_of_integral_shift (h : DominantIntegral H Δ (lam+ρ)) : Verma.ShiftedDominant H Δ lam := by
  intro a ha k hk he
  obtain ⟨n,hn⟩ := Verma.ShiftedDominantEmbeddings.positive_coroot_nat H Δ lam h a ha
  have hn' : ((n:ℤ):K) = (k:K) := (by simpa only [Int.cast_natCast] using hn.symm.trans he)
  have hz := Int.cast_injective (α := K) hn'
  omega

/-- The actual chosen integral wall weight is shifted dominant. -/
theorem wall_shiftedDominant (hd : DominantIntegral H Δ lam) (i : Δ.support) :
    Verma.ShiftedDominant H Δ (TranslationSimpleWallWeight.wallWeight H Δ lam i) := by
  apply shiftedDominant_of_integral_shift
  intro j
  have h := TranslationSimpleWallWeight.wall_shifted_eval H Δ lam i j
  have hc : (rootSystem H).coroot j = (generatorBasis H Δ).h' j :=
    (Subtype.ext (generatorBasis_h H Δ j)).symm
  rw [hc] at h
  by_cases hji : j=i
  · exact ⟨0,by simpa only [if_pos hji,Nat.cast_zero] using h⟩
  · obtain ⟨m,hm⟩ := hd j
    refine ⟨m+1,?_⟩
    simpa only [if_neg hji,LinearMap.add_apply,hm,Center.rho_coroot,Nat.cast_succ] using h

/-- The dominant Verma is the actual central-block projective cover. -/
theorem dominantVerma_projectiveIso (hd : DominantIntegral H Δ lam) :
    Nonempty (orbitVerma H Δ lam (1:W) ≅ centralProjective H Δ χ lam rfl) := by
  have hdom := shiftedDominant_of_integral_shift H Δ lam
    (FiniteRepresentation.dominantIntegral_add H Δ hd (Center.rho_dominantIntegral H Δ))
  have h := TranslationRootCosetDominant.blockVerma_iso_projective H Δ χ lam rfl hdom
  simpa only [orbitVerma,OneMemClass.coe_one,Center.dotAction_one] using h

/-- The first wall crossing of the dominant Verma is precisely the projective
cover at the simple right translate of the dominant label. -/
theorem atSimple_dominantVerma_projectiveIso (hd : DominantIntegral H Δ lam) (i : Δ.support) :
    Nonempty ((atSimple H Δ lam hd i).obj (orbitVerma H Δ lam (1:W)) ≅
      centralProjective H Δ χ (Center.dotAction H Δ (weylSimple H Δ i).val lam)
        (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (weylSimple H Δ i) lam))) := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let mu := TranslationSimpleWallWeight.wallWeight H Δ lam i
  let hm := TranslationSimpleWallWeight.wall_integral H Δ lam hl i
  let v := weylSimple H Δ i
  let T := translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)
  let R := translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)
  let P := centralProjective H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ v.val mu)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v mu))
  obtain ⟨hf,hi,hu⟩ := TranslationSimpleWallWeight.setup H Δ lam hd i
  have hsurv : ¬ IsZero (T.obj (TranslationIntegralEquivalence.orbitSimple H Δ lam v)) := by
    apply (TranslationSingleWall.nonzero_iff_length_decreases H Δ lam mu hd hm i hf hi hu v).mpr
    dsimp [v]
    rw [weylSimple_mul_self,weylLength_one,weylLength_simple]
    decide
  obtain ⟨e₀⟩ := TranslationIntegralFacet.translated_verma H Δ _ lam mu hl hm hf (1:W)
  have e₁ : T.obj (orbitVerma H Δ lam (1:W)) ≅ blockVerma H Δ (Center.centralCharacter H Δ mu) mu rfl := by
    simpa only [orbitVerma,OneMemClass.coe_one,Center.dotAction_one] using e₀
  obtain ⟨e₂⟩ := TranslationRootCosetDominant.blockVerma_iso_projective H Δ
    (Center.centralCharacter H Δ mu) mu rfl (wall_shiftedDominant H Δ lam hd i)
  have hv : Center.dotAction H Δ v.val mu = mu := by
    have h := (TranslationSingleWall.fiber_iff H Δ lam mu hd hm i hf.2.1 hi hu (1:W) v).mpr (Or.inr (by simp [v]))
    simpa only [OneMemClass.coe_one,Center.dotAction_one] using h
  have hP (η : H →ₗ[K] K) (hη : Center.centralCharacter H Δ η = Center.centralCharacter H Δ mu)
      (he : η = mu) :
      centralProjective H Δ (Center.centralCharacter H Δ mu) mu rfl =
        centralProjective H Δ (Center.centralCharacter H Δ mu) η hη := by
    subst η
    rfl
  let e₃ : centralProjective H Δ (Center.centralCharacter H Δ mu) mu rfl ≅ P := eqToIso (hP _ _ hv)
  obtain ⟨e₄⟩ := TranslationReverseProjective.projective_iso H Δ lam mu hd hm v hf hsurv
  exact ⟨R.mapIso (e₁ ≪≫ e₂ ≪≫ e₃) ≪≫ e₄⟩

end BGG.TranslationWallWord