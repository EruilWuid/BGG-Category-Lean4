import BGG.CategoryO.TranslationCharacters
import BGG.CategoryO.TranslationSingleWall
import BGG.CategoryO.TranslationReverseProjective
import BGG.CategoryO.ProjectiveMultiplicity

/-! Doubling of characters on a single wall and its actual multiplicity consequence. -/
noncomputable section
namespace BGG.TranslationWallRoundTrip

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO TranslationFunctors TranslationVermaFiltration TranslationIntegralEquivalence
open TranslationReverseVerma TranslationCharacters
open Weight Weight.RationalWeylDistance Weight.RationalRootBaseTransport Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
set_option maxHeartbeats 3500000

/-- Translating a wall simple out and back doubles its actual formal character. -/
theorem simple_character_double (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (i : Δ.support)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hi : (rationalPairing H).coroot' i (TranslationIntegralFacet.shifted H Δ mu hm) = 0)
    (hu : ∀ j : Δ.support, (rationalPairing H).coroot' j (TranslationIntegralFacet.shifted H Δ mu hm) = 0 → j = i)
    (w : W) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let T := translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)
    let R := translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)
    let ν := Center.dotAction H Δ w.val mu
    objCharacter H Δ ((centralCategoryToO H Δ (Center.centralCharacter H Δ mu)).obj
      (T.obj (R.obj (orbitSimple H Δ mu w)))) = simpleCharacterBasis H Δ ν + simpleCharacterBasis H Δ ν := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let h := Center.integralWeight_sub H Δ hm hl
  let hr := Center.integralWeight_sub H Δ hl hm
  let T := translation H Δ lam mu h
  let R := translation H Δ mu lam hr
  let J := centralCategoryToO H Δ χ
  let I := centralCategoryToO H Δ ψ
  let a : T ⊣ R := TranslationAdjunction.adjunction H Δ lam mu h hr
  let b : R ⊣ T := TranslationAdjunction.adjunction H Δ mu lam hr h
  letI : T.IsLeftAdjoint := a.isLeftAdjoint
  letI : T.IsRightAdjoint := b.isRightAdjoint
  letI : R.IsLeftAdjoint := b.isLeftAdjoint
  letI : R.IsRightAdjoint := a.isRightAdjoint
  obtain ⟨F,hF⟩ := exists_block_characterMap H Δ χ ψ T
  obtain ⟨G,hG⟩ := exists_block_characterMap H Δ ψ χ R
  let η (v : W) := Center.dotAction H Δ v.val lam
  let ν (v : W) := Center.dotAction H Δ v.val mu
  let V (v : W) := blockVerma H Δ χ (η v) (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v lam))
  let W' (v : W) := blockVerma H Δ ψ (ν v) (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v mu))
  let s := weylSimple H Δ i
  have he (v : W) : Nonempty (T.obj (V v) ≅ W' v) :=
    TranslationIntegralFacet.translated_verma H Δ _ lam mu hl hm hf v
  have hforward (v : W) : F (vermaCharacterBasis H Δ (η v)) = vermaCharacterBasis H Δ (ν v) := by
    obtain ⟨e⟩ := he v
    have hc := (hF (V v)).trans (objCharacter_eq_of_iso H Δ (I.mapIso e))
    simpa only [V,W',I,J,χ,ψ,objCharacter_blockVerma] using hc
  have hreverse (v : W) : G (vermaCharacterBasis H Δ (ν v)) =
      vermaCharacterBasis H Δ (η v) + vermaCharacterBasis H Δ (η (v*s)) := by
    obtain ⟨e⟩ := he v
    have hc : objCharacter H Δ (J.obj (R.obj (T.obj (V v)))) =
        vermaCharacterBasis H Δ (η v) + vermaCharacterBasis H Δ (η (v*s)) := by
      apply Subtype.ext
      change BGG.formalCharacter H (R.obj (T.obj (V v))).obj =
        (vermaCharacterBasis H Δ (η v)).val + (vermaCharacterBasis H Δ (η (v*s))).val
      rw [vermaCharacterBasis_val, vermaCharacterBasis_val]
      exact TranslationSingleWall.wallCrossing_verma_character H Δ lam mu hd hm i hf hi hu v
    have h := (hG (W' v)).trans ((objCharacter_eq_of_iso H Δ (J.mapIso (R.mapIso e))).symm.trans hc)
    simpa only [W',I,J,χ,ψ,objCharacter_blockVerma] using h
  let Lattice := characterLattice H Δ
  let D : Lattice →ₗ[ℤ] Lattice := F.comp G - (LinearMap.id + LinearMap.id)
  have hD : ∀ x, Center.centralCharacter H Δ x = Center.centralCharacter H Δ (ν w) →
      D (vermaCharacterBasis H Δ x) = 0 := by
    intro x hx
    have hν : Center.centralCharacter H Δ (ν w) = ψ := AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu)
    obtain ⟨v,rfl⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ x mu).mp (hx.trans hν)
    have hv : ν (v*s) = ν v :=
      (TranslationSingleWall.fiber_iff H Δ lam mu hd hm i hf.2.1 hi hu v (v*s)).mpr (Or.inr rfl)
    change D (vermaCharacterBasis H Δ (ν v)) = 0
    simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply]
    rw [hreverse v, map_add, hforward v, hforward (v*s), hv, sub_self]
  have hS := apply_simple_eq_zero_of_verma H Δ (ν w) D hD
  have hadd : F (G (simpleCharacterBasis H Δ (ν w))) =
      simpleCharacterBasis H Δ (ν w) + simpleCharacterBasis H Δ (ν w) := by
    exact sub_eq_zero.mp hS
  have hback := hG (orbitSimple H Δ mu w)
  rw [objCharacter_orbitSimple] at hback
  rw [hback, hF] at hadd
  exact hadd

/-- Hom from the actual block projective cover computes simple composition multiplicity. -/
theorem projective_hom_multiplicity (χ : Subalgebra.center K U →ₐ[K] K)
    (ν : H →ₗ[K] K) (hν : Center.centralCharacter H Δ ν = χ) (X : CentralCategory H Δ χ) :
    (finrank K (centralProjective H Δ χ ν hν ⟶ X) : ℤ) = characterMultiplicity H Δ X.property.1 ν := by
  rw [(inclusionHom H Δ χ (centralProjective H Δ χ ν hν) X).finrank_eq]
  exact ProjectiveMultiplicity.finrank_P_hom_eq_characterMultiplicity H Δ ν ((centralCategoryToO H Δ χ).obj X)

/-- The coefficient of any surviving label is twice the indicator of the source wall weight. -/
theorem surviving_multiplicity (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (i : Δ.support)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hi : (rationalPairing H).coroot' i (TranslationIntegralFacet.shifted H Δ mu hm) = 0)
    (hu : ∀ j : Δ.support, (rationalPairing H).coroot' j (TranslationIntegralFacet.shifted H Δ mu hm) = 0 → j = i)
    (w v : W) (hv : weylLength H Δ (v * weylSimple H Δ i) < weylLength H Δ v) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let R := translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)
    let Z := R.obj (orbitSimple H Δ mu w)
    characterMultiplicity H Δ Z.property.1 (Center.dotAction H Δ v.val lam) =
      if Center.dotAction H Δ v.val mu = Center.dotAction H Δ w.val mu then 2 else 0 := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let h := Center.integralWeight_sub H Δ hm hl
  let hr := Center.integralWeight_sub H Δ hl hm
  let T := translation H Δ lam mu h
  let R := translation H Δ mu lam hr
  let a : R ⊣ T := TranslationAdjunction.adjunction H Δ mu lam hr h
  let η := Center.dotAction H Δ v.val lam
  let ν := Center.dotAction H Δ v.val mu
  let νw := Center.dotAction H Δ w.val mu
  let hη : Center.centralCharacter H Δ η = χ := AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v lam)
  let hν : Center.centralCharacter H Δ ν = ψ := AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v mu)
  let Z := R.obj (orbitSimple H Δ mu w)
  let P := centralProjective H Δ ψ ν hν
  let P' := centralProjective H Δ χ η hη
  have hsurv := (TranslationSingleWall.nonzero_iff_length_decreases H Δ lam mu hd hm i hf hi hu v).mpr hv
  obtain ⟨e⟩ := TranslationReverseProjective.projective_iso H Δ lam mu hd hm v hf hsurv
  let e' : R.obj P ≅ P' := e
  have hdims := ((Linear.homCongr K e'.symm (Iso.refl Z)).finrank_eq.trans
    (linearAdjointHom (K := K) a P Z).finrank_eq)
  have hc := congrArg ((simpleCharacterBasis H Δ).coord ν)
    (simple_character_double H Δ lam mu hd hm i hf hi hu w)
  have htwo : characterMultiplicity H Δ (T.obj Z).property.1 ν = (if ν = νw then 2 else 0) := by
    simp only [map_add, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply] at hc
    change characterMultiplicity H Δ (T.obj Z).property.1 ν =
      (if νw = ν then 1 else 0) + (if νw = ν then 1 else 0) at hc
    by_cases he : ν = νw
    · simpa only [if_pos he, if_pos he.symm, one_add_one_eq_two] using hc
    · simpa only [if_neg he, if_neg (Ne.symm he), add_zero] using hc
  calc
    characterMultiplicity H Δ Z.property.1 η = (finrank K (P' ⟶ Z) : ℤ) :=
      (projective_hom_multiplicity H Δ χ η hη Z).symm
    _ = (finrank K (P ⟶ T.obj Z) : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) hdims
    _ = (if ν = νw then 2 else 0) := (projective_hom_multiplicity H Δ ψ ν hν (T.obj Z)).trans htwo

/-- Humphreys 7.14(d), in the integral single-wall case. -/
theorem surviving_multiplicity_eq_two (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (i : Δ.support)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hi : (rationalPairing H).coroot' i (TranslationIntegralFacet.shifted H Δ mu hm) = 0)
    (hu : ∀ j : Δ.support, (rationalPairing H).coroot' j (TranslationIntegralFacet.shifted H Δ mu hm) = 0 → j = i)
    (w : W) (hw : weylLength H Δ (w * weylSimple H Δ i) < weylLength H Δ w) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let R := translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)
    let Z := R.obj (orbitSimple H Δ mu w)
    characterMultiplicity H Δ Z.property.1 (Center.dotAction H Δ w.val lam) = 2 := by
  simpa only [ite_true] using surviving_multiplicity H Δ lam mu hd hm i hf hi hu w w hw

/-- Humphreys 7.14(f): any other composition factor of the reverse-translated simple is killed. -/
theorem other_factor_isZero_forward (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (i : Δ.support)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hi : (rationalPairing H).coroot' i (TranslationIntegralFacet.shifted H Δ mu hm) = 0)
    (hu : ∀ j : Δ.support, (rationalPairing H).coroot' j (TranslationIntegralFacet.shifted H Δ mu hm) = 0 → j = i)
    (w v : W) (hw : weylLength H Δ (w * weylSimple H Δ i) < weylLength H Δ w) (hne : v ≠ w)
    (hpos : let hl := Center.integralWeight_of_dominantIntegral H Δ hd
      let R := translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)
      let Z := R.obj (orbitSimple H Δ mu w)
      0 < characterMultiplicity H Δ Z.property.1 (Center.dotAction H Δ v.val lam)) :
    IsZero ((translation H Δ lam mu (Center.integralWeight_sub H Δ hm
      (Center.integralWeight_of_dominantIntegral H Δ hd))).obj (orbitSimple H Δ lam v)) := by
  by_contra hv
  have hcrit (x : W) := TranslationSingleWall.nonzero_iff_length_decreases H Δ lam mu hd hm i hf hi hu x
  have hmult := surviving_multiplicity H Δ lam mu hd hm i hf hi hu w v ((hcrit v).mp hv)
  have he : Center.dotAction H Δ v.val mu = Center.dotAction H Δ w.val mu := by
    by_contra hn
    rw [if_neg hn] at hmult
    exact (ne_of_gt hpos) hmult
  obtain ⟨u,_,hu'⟩ := TranslationWallFiber.existsUnique_surviving_label H Δ lam mu hd hm w hf
  exact hne ((hu' v ⟨he,hv⟩).trans (hu' w ⟨rfl,(hcrit w).mpr hw⟩).symm)

end BGG.TranslationWallRoundTrip
