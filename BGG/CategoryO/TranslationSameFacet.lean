import BGG.CategoryO.TranslationSimple
import BGG.CategoryO.TranslationHomological

/-! Simple modules survive translation between weights of the same integral facet. -/
noncomputable section
namespace BGG.TranslationSameFacet
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open TranslationFunctors TranslationVermaFiltration
open Weight.RationalWeylDistance Verma.FiniteSimpleRationalNorm
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 2400000

/-- Mutually matching Verma translations imply that the source simple survives,
and its image is the corresponding target simple. -/
theorem simple_iso_of_verma_iso (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) (h' : Center.IntegralWeight H Δ (lam-mu))
    (w : (rootSystem H).weylGroup)
    (hf : Nonempty ((translation H Δ lam mu h).obj
      (blockVerma H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ w.val lam)
        (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))) ≅
      blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ w.val mu)
        (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))))
    (hr : Nonempty ((translation H Δ mu lam h').obj
      (blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ w.val mu)
        (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))) ≅
      blockVerma H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ w.val lam)
        (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam)))) :
    let S := centralSimple H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ w.val lam)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
    let R := centralSimple H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ w.val mu)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
    Nonempty ((translation H Δ lam mu h).obj S ≅ R) := by
  classical
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let η := Center.dotAction H Δ w.val lam
  let ν := Center.dotAction H Δ w.val mu
  let hχ : Center.centralCharacter H Δ η = χ := AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam)
  let hψ : Center.centralCharacter H Δ ν = ψ := AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu)
  let V := blockVerma H Δ χ η hχ
  let W := blockVerma H Δ ψ ν hψ
  let S := centralSimple H Δ χ η hχ
  let R := centralSimple H Δ ψ ν hψ
  let T := translation H Δ lam mu h
  let T' := translation H Δ mu lam h'
  let J := centralCategoryToO H Δ ψ
  obtain ⟨e⟩ := hr
  let q : V ⟶ S := ObjectProperty.homMk (ModuleCat.ofHom (Verma.maximalSubmodule H Δ η).mkQ)
  have hq : q ≠ 0 := by
    intro hz
    exact Verma.simpleGenerator_ne_zero H Δ η
      (DFunLike.congr_fun (congrArg (fun a => a.hom.hom) hz) (Verma.generator H Δ η))
  let e' : T'.obj W ≅ V := e
  letI : IsIso e'.hom := e'.isIso_hom
  letI : Epi e'.hom := IsIso.epi_of_iso _
  have he : e'.hom ≫ q ≠ 0 := fun hz => hq ((cancel_epi e'.hom).mp (by simpa only [comp_zero] using hz))
  let adj := TranslationAdjunction.adjunction H Δ mu lam h' h
  let g : W ⟶ T.obj S := adj.homEquiv W S (e'.hom ≫ q)
  have hg : g ≠ 0 := by
    intro hz
    apply he
    apply (adj.homEquiv W S).injective
    have hzero : adj.homEquiv W S (0 : T'.obj W ⟶ S) = 0 := by
      rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
    exact hz.trans hzero.symm
  obtain hzero | hiso := TranslationSimple.isZero_or_simple_of_verma_iso H Δ lam mu h w hf
  · exfalso
    apply hg
    apply J.map_injective
    rw [Functor.map_zero]
    exact hzero.eq_of_tgt _ _
  · obtain ⟨iso⟩ := hiso
    exact ⟨J.preimageIso (show J.obj (T.obj S) ≅ J.obj R from iso)⟩

/-- In the same integral facet, the simple at each Weyl label translates to
the corresponding simple. The reverse adjunction detects nonvanishing. -/
theorem simple_iso (B : (rationalPairing H).Base) (lam mu : H →ₗ[K] K)
    (hl : Center.IntegralWeight H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) B (TranslationIntegralFacet.shifted H Δ lam hl)
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hr : InFaceClosure (rationalPairing H) B (TranslationIntegralFacet.shifted H Δ mu hm)
      (TranslationIntegralFacet.shifted H Δ lam hl))
    (w : (rootSystem H).weylGroup) :
    let S := centralSimple H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ w.val lam)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
    let R := centralSimple H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ w.val mu)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
    Nonempty ((translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)).obj S ≅ R) :=
  simple_iso_of_verma_iso H Δ lam mu (Center.integralWeight_sub H Δ hm hl)
    (Center.integralWeight_sub H Δ hl hm) w
    (TranslationIntegralFacet.translated_verma H Δ B lam mu hl hm hf w)
    (TranslationIntegralFacet.translated_verma H Δ B mu lam hm hl hr w)

end BGG.TranslationSameFacet
