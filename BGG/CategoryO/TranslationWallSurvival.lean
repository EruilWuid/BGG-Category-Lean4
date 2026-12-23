import BGG.CategoryO.BlockSimpleFactors
import BGG.CategoryO.TranslationWallVanish

/-! Translation to an integral facet closure at a maximal Bruhat label in its fiber. -/
noncomputable section
namespace BGG.TranslationWallSurvival
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open TranslationFunctors TranslationVermaFiltration TranslationIntegralEquivalence
open Weight.RationalWeylDistance Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 2800000

/-- Maximality in the actual strong-linkage fiber makes the simple survive. -/
theorem survives_of_linkage_maximal
    (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
    (w : (rootSystem H).weylGroup)
    (hforward : ∀ z : (rootSystem H).weylGroup, Nonempty
      ((translation H Δ lam mu h).obj (orbitVerma H Δ lam z) ≅ orbitVerma H Δ mu z))
    (hmax : ∀ v : (rootSystem H).weylGroup,
      Verma.StrongLinkage H Δ (Center.dotAction H Δ v.val lam) (Center.dotAction H Δ w.val lam) →
      Center.dotAction H Δ v.val mu = Center.dotAction H Δ w.val mu →
      Center.dotAction H Δ v.val lam = Center.dotAction H Δ w.val lam) :
    Nonempty ((translation H Δ lam mu h).obj (orbitSimple H Δ lam w) ≅ orbitSimple H Δ mu w) := by
  classical
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let η := Center.dotAction H Δ w.val lam
  let ν := Center.dotAction H Δ w.val mu
  let V := blockVerma H Δ χ η (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
  let W := blockVerma H Δ ψ ν (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
  let R := orbitSimple H Δ mu w
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T := translation H Δ lam mu h
  letI : T.IsLeftAdjoint := (TranslationAdjunction.adjunction H Δ lam mu h h').isLeftAdjoint
  letI : T.IsRightAdjoint := (TranslationAdjunction.adjunction H Δ mu lam h' h).isRightAdjoint
  let J := centralCategoryToO H Δ ψ
  obtain ⟨e⟩ := hforward w
  let e' : T.obj V ≅ W := e
  letI : IsIso e'.hom := e'.isIso_hom
  letI : Epi e'.hom := IsIso.epi_of_iso _
  let q : W ⟶ R := ObjectProperty.homMk (ModuleCat.ofHom (Verma.maximalSubmodule H Δ ν).mkQ)
  have hq : q ≠ 0 := by
    intro hz
    exact Verma.simpleGenerator_ne_zero H Δ ν
      (DFunLike.congr_fun (congrArg (fun a => a.hom.hom) hz) (Verma.generator H Δ ν))
  have hqr : e'.hom ≫ q ≠ 0 := fun hz =>
    hq ((cancel_epi e'.hom).mp (by simpa only [comp_zero] using hz))
  obtain ⟨v,hv,f,hf₀⟩ := BlockSimpleFactors.exists_simple_factor H Δ lam T V R (e'.hom ≫ q) hqr
  have hb := Verma.strongLinkage_of_characterMultiplicity_pos H Δ η _ hv
  obtain hz | hiso := TranslationSimple.isZero_or_simple_of_verma_iso H Δ lam mu h v (hforward v)
  · exfalso
    apply hf₀
    apply J.map_injective
    rw [Functor.map_zero]
    exact hz.eq_of_src _ _
  · obtain ⟨iso⟩ := hiso
    let u : T.obj (orbitSimple H Δ lam v) ≅ orbitSimple H Δ mu v := J.preimageIso iso
    letI : IsIso u.inv := u.isIso_inv
    letI : Epi u.inv := IsIso.epi_of_iso _
    let z : orbitSimple H Δ mu v ⟶ R := u.inv ≫ f
    have hz : z ≠ 0 := fun h => hf₀ ((cancel_epi u.inv).mp (by simpa only [z,comp_zero] using h))
    have he : Center.dotAction H Δ v.val mu = ν := by
      by_contra hne
      apply hz
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      exact Verma.simple_hom_eq_zero_of_ne H Δ _ _ hne z.hom.hom
    have hvw := hmax v hb he
    let ew : orbitSimple H Δ lam w ≅ orbitSimple H Δ lam v :=
      ObjectProperty.isoMk _ (eqToIso (congrArg
        (fun a => ModuleCat.of (UniversalEnvelopingAlgebra K L) (Verma.SimpleQuotient H Δ a)) hvw.symm))
    let ev : orbitSimple H Δ mu v ≅ R :=
      ObjectProperty.isoMk _ (eqToIso (congrArg
        (fun a => ModuleCat.of (UniversalEnvelopingAlgebra K L) (Verma.SimpleQuotient H Δ a)) he))
    exact ⟨T.mapIso ew ≪≫ u ≪≫ ev⟩

/-- Maximality in the Bruhat fiber of the translated weight forces the simple
to survive translation into the closure of the integral facet. -/
theorem survives_of_bruhat_maximal
    (B : (rationalPairing H).Base) (lam mu : H →ₗ[K] K)
    (hd : DominantIntegral H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) B
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (w : (rootSystem H).weylGroup)
    (hmax : ∀ v : (rootSystem H).weylGroup, Weight.WeylBruhatLE H Δ w v →
      Center.dotAction H Δ v.val mu = Center.dotAction H Δ w.val mu → v = w) :
    Nonempty ((translation H Δ lam mu
      (Center.integralWeight_sub H Δ hm (Center.integralWeight_of_dominantIntegral H Δ hd))).obj
      (orbitSimple H Δ lam w) ≅ orbitSimple H Δ mu w) := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  apply survives_of_linkage_maximal H Δ lam mu (Center.integralWeight_sub H Δ hm hl) w
    (TranslationIntegralFacet.translated_verma H Δ B lam mu hl hm hf)
  intro v hlink he
  have hv := hmax v ((Weight.dominant_strongLinkage_iff_weylBruhatLE H Δ hd v w).mp hlink) he
  rw [hv]

/-- On a dominant integral source orbit, precisely the maximal Bruhat labels in
their target fibers survive. -/
theorem nonzero_iff_bruhat_maximal
    (B : (rationalPairing H).Base) (lam mu : H →ₗ[K] K)
    (hd : DominantIntegral H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) B
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm)) (w : (rootSystem H).weylGroup) :
    ¬ IsZero ((translation H Δ lam mu
      (Center.integralWeight_sub H Δ hm (Center.integralWeight_of_dominantIntegral H Δ hd))).obj
      (orbitSimple H Δ lam w)) ↔
      ∀ v : (rootSystem H).weylGroup, Weight.WeylBruhatLE H Δ w v →
        Center.dotAction H Δ v.val mu = Center.dotAction H Δ w.val mu → v = w := by
  classical
  constructor
  · intro h v hb he
    by_contra hv
    exact h (TranslationWallVanish.isZero_of_collapsed_bruhat H Δ B lam mu hd hm hf w v (hb)
      (Ne.symm hv) he)
  · intro h hz
    obtain ⟨e⟩ := survives_of_bruhat_maximal H Δ B lam mu hd hm hf w h
    have hz' : IsZero (orbitSimple H Δ mu w) := hz.of_iso e.symm
    let ν := Center.dotAction H Δ w.val mu
    have hzero := congrArg (fun a => a.hom.hom) ((IsZero.iff_id_eq_zero (orbitSimple H Δ mu w)).mp hz')
    exact Verma.simpleGenerator_ne_zero H Δ ν
      (DFunLike.congr_fun hzero (Verma.simpleGenerator H Δ ν))

end BGG.TranslationWallSurvival
