import BGG.CategoryO.TranslationWallFiber
import BGG.CategoryO.TranslationReverseVerma

/-! Hom against the simple labels detects the translated projective cover. -/
noncomputable section
namespace BGG.TranslationReverseProjective
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open TranslationFunctors TranslationIntegralEquivalence TranslationReverseVerma
open Weight.RationalWeylDistance Verma.FiniteSimpleRationalNorm Weight.RationalRootBaseTransport
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 3200000

private theorem simpleObj_not_zero (ν : H →ₗ[K] K) :
    ¬ IsZero (NativeVermaExtensions.simpleObj H Δ ν) := by
  intro hz
  have h := (IsZero.iff_id_eq_zero _).mp hz
  exact Verma.simpleGenerator_ne_zero H Δ ν
    (DFunLike.congr_fun (congrArg (fun f => f.hom.hom) h) (Verma.simpleGenerator H Δ ν))

/-- The reverse translated projective has the diagonal Hom dimensions of the
projective cover at the unique surviving label. -/
theorem finrank_hom_simple (lam mu : H →ₗ[K] K)
    (hd : DominantIntegral H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (w t : (rootSystem H).weylGroup)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hw : ¬ IsZero ((translation H Δ lam mu
      (Center.integralWeight_sub H Δ hm (Center.integralWeight_of_dominantIntegral H Δ hd))).obj
      (orbitSimple H Δ lam w))) :
    let ν := Center.dotAction H Δ w.val mu
    let P := centralProjective H Δ (Center.centralCharacter H Δ mu) ν
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
    let T' := translation H Δ mu lam
      (Center.integralWeight_sub H Δ (Center.integralWeight_of_dominantIntegral H Δ hd) hm)
    finrank K (T'.obj P ⟶ orbitSimple H Δ lam t) = if w = t then 1 else 0 := by
  classical
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let ψ := Center.centralCharacter H Δ mu
  let ν := Center.dotAction H Δ w.val mu
  let ξ := Center.dotAction H Δ t.val mu
  let P := centralProjective H Δ ψ ν (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
  let h := Center.integralWeight_sub H Δ hm hl
  let h' := Center.integralWeight_sub H Δ hl hm
  let T := translation H Δ lam mu h
  let T' := translation H Δ mu lam h'
  let S := orbitSimple H Δ lam t
  let a : T' ⊣ T := TranslationAdjunction.adjunction H Δ mu lam h' h
  let J := centralCategoryToO H Δ ψ
  letI : J.Additive := { map_add := rfl }
  change finrank K (T'.obj P ⟶ S) = _
  refine (linearAdjointHom (K := K) a P S).finrank_eq.trans
    ((inclusionHom H Δ ψ P (T.obj S)).finrank_eq.trans ?_)
  obtain hz | hiso := TranslationSimple.isZero_or_simple H Δ _ lam mu hl hm hf t
  · have hz' : IsZero (T.obj S) := by
      apply (IsZero.iff_id_eq_zero _).mpr
      apply J.map_injective
      calc
        _ = 𝟙 (J.obj (T.obj S)) := J.map_id _
        _ = 0 := (IsZero.iff_id_eq_zero _).mp hz
        _ = _ := (J.map_zero _ _).symm
    have hne : w ≠ t := by
      intro he
      subst t
      exact hw hz'
    letI : Subsingleton (J.obj P ⟶ J.obj (T.obj S)) := ⟨fun f g => hz.eq_of_tgt f g⟩
    rw [finrank_zero_of_subsingleton,if_neg hne]
  · obtain ⟨e⟩ := hiso
    have hn : ¬ IsZero (T.obj S) := by
      intro hz
      exact simpleObj_not_zero H Δ ξ ((J.map_isZero hz).of_iso e.symm)
    have ht : (ν = ξ) ↔ w = t := by
      constructor
      · intro he
        obtain ⟨v,_,hunique⟩ := TranslationWallFiber.existsUnique_surviving_label H Δ lam mu hd hm w hf
        exact (hunique w ⟨rfl,hw⟩).trans (hunique t ⟨he.symm,hn⟩).symm
      · intro he
        subst t
        rfl
    have hdim :
        finrank K (J.obj P ⟶ J.obj (T.obj S)) =
          finrank K (ProjectiveClassification.P H Δ ν ⟶ NativeVermaExtensions.simpleObj H Δ ξ) :=
      (Linear.homCongr K (Iso.refl (J.obj P)) e).finrank_eq
    refine hdim.trans ((ProjectiveHom.finrank_P_hom_simple H Δ ν ξ).trans ?_)
    by_cases he : ν = ξ
    · simp only [if_pos he, if_pos (ht.mp he)]
    · simp only [if_neg he, if_neg (fun h => he (ht.mpr h))]

/-- Two Weyl labels with the same dot weight give the same actual central-block simple. -/
theorem orbitSimple_eq_of_weight (lam : H →ₗ[K] K) (w t : (rootSystem H).weylGroup)
    (h : Center.dotAction H Δ w.val lam = Center.dotAction H Δ t.val lam) :
    orbitSimple H Δ lam w = orbitSimple H Δ lam t := by
  unfold orbitSimple
  congr

/-- A nonzero map to the sole simple detected by one-dimensional Hom is essential. -/
theorem essential_of_simple_hom_dimensions (lam : H →ₗ[K] K)
    (A : CentralCategory H Δ (Center.centralCharacter H Δ lam))
    (w : (rootSystem H).weylGroup) (q : A ⟶ orbitSimple H Δ lam w) (hq : q ≠ 0)
    (hdim : ∀ t : (rootSystem H).weylGroup, finrank K (A ⟶ orbitSimple H Δ lam t) =
      if Center.dotAction H Δ w.val lam = Center.dotAction H Δ t.val lam then 1 else 0) :
    FiniteLengthProjectiveCover.IsEssential H Δ ((centralCategoryToO H Δ (Center.centralCharacter H Δ lam)).map q) := by
  classical
  let χ := Center.centralCharacter H Δ lam
  let U := UniversalEnvelopingAlgebra K L
  let η := Center.dotAction H Δ w.val lam
  let J := centralCategoryToO H Δ χ
  have hA : IsInCategoryO K L H (nPos H Δ) A.obj := A.property.1
  letI : IsNoetherian U A.obj := (isFiniteLength_iff_isNoetherian_isArtinian.mp (hA.isFiniteLength H Δ)).1
  have hCoatomic : IsCoatomic (Submodule U A.obj) := inferInstance
  intro T ht
  by_contra hT
  obtain ⟨Q,hQ,hTQ⟩ := (hCoatomic.eq_top_or_exists_le_coatom (show Submodule U A.obj from T)).resolve_left hT
  let D : CentralCategory H Δ χ := ⟨ModuleCat.of U (A.obj ⧸ Q),
    centralBlockProperty_quotient H Δ χ A.obj A.property Q⟩
  have hs : IsSimpleModule U D.obj := isSimpleModule_iff_isCoatom.mpr hQ
  obtain ⟨t,⟨e⟩⟩ := simple_is_orbit H Δ lam D hs
  let p : A ⟶ D := ObjectProperty.homMk (ModuleCat.ofHom Q.mkQ)
  let r : A ⟶ orbitSimple H Δ lam t := p ≫ e.hom
  letI : Epi p := (centralCategory_epi_iff_surjective H Δ χ p).mpr Q.mkQ_surjective
  letI : Epi r := by dsimp only [r]; infer_instance
  have nonzero_simple_epi (v : (rootSystem H).weylGroup)
      (b : A ⟶ orbitSimple H Δ lam v) [Epi b] : b ≠ 0 := by
    intro hz
    let ζ := Center.dotAction H Δ v.val lam
    obtain ⟨x,hx⟩ := (centralCategory_epi_iff_surjective H Δ χ b).mp inferInstance (Verma.simpleGenerator H Δ ζ)
    change b.hom.hom x = Verma.simpleGenerator H Δ ζ at hx
    rw [hz] at hx
    change 0 = Verma.simpleGenerator H Δ ζ at hx
    exact Verma.simpleGenerator_ne_zero H Δ ζ hx.symm
  have he : Center.dotAction H Δ w.val lam = Center.dotAction H Δ t.val lam := by
    by_contra hne
    let eH := inclusionHom H Δ χ A (orbitSimple H Δ lam t)
    letI := categoryO_hom_finite H Δ (J.obj A) (J.obj (orbitSimple H Δ lam t))
    letI : Module.Finite K (A ⟶ orbitSimple H Δ lam t) :=
      Module.Finite.of_injective eH.toLinearMap eH.injective
    have hz : finrank K (A ⟶ orbitSimple H Δ lam t) = 0 := by
      simpa only [if_neg hne] using hdim t
    exact nonzero_simple_epi t r (@Subsingleton.elim _ (Module.finrank_zero_iff.mp hz) _ _)
  have hD : Nonempty (D ≅ orbitSimple H Δ lam w) :=
    ⟨e ≪≫ eqToIso (orbitSimple_eq_of_weight H Δ lam w t he).symm⟩
  obtain ⟨e'⟩ := hD
  let r' : A ⟶ orbitSimple H Δ lam w := p ≫ e'.hom
  letI : Epi r' := by dsimp only [r']; infer_instance
  have h₁ : finrank K (A ⟶ orbitSimple H Δ lam w) = 1 := by simpa using hdim w
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one h₁ hq r'
  have hcn : c ≠ 0 := fun hz => nonzero_simple_epi w r' (by simpa only [hz,zero_smul] using hc.symm)
  obtain ⟨v,hv⟩ := ht (Verma.simpleGenerator H Δ η)
  have hqv : q.hom.hom v.val = Verma.simpleGenerator H Δ η := hv
  have hrv : r'.hom.hom v.val = 0 := by
    have hz : Q.mkQ v.val = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr (hTQ v.property)
    have hpz : p.hom.hom v.val = 0 := hz
    calc
      r'.hom.hom v.val = e'.hom.hom.hom (p.hom.hom v.val) := rfl
      _ = 0 := by rw [hpz,map_zero]
  have hh := DFunLike.congr_fun (congrArg (fun f => f.hom.hom) hc) v.val
  change (algebraMap K U c) • q.hom.hom v.val = r'.hom.hom v.val at hh
  rw [hqv,hrv] at hh
  have hz : c • Verma.simpleGenerator H Δ η = 0 :=
    (algebraMap_smul U c (Verma.simpleGenerator H Δ η)).symm.trans hh
  exact Verma.simpleGenerator_ne_zero H Δ η ((smul_eq_zero.mp hz).resolve_left hcn)

/-- Hom dimensions at distinct highest weights identify the actual projective cover,
even if different Weyl elements label the same simple in a singular block. -/
theorem projective_iso_of_simple_hom_dimensions (lam : H →ₗ[K] K)
    (A : CentralCategory H Δ (Center.centralCharacter H Δ lam)) (hA : Projective A)
    (w : (rootSystem H).weylGroup)
    (hdim : ∀ t : (rootSystem H).weylGroup, finrank K (A ⟶ orbitSimple H Δ lam t) =
      if Center.dotAction H Δ w.val lam = Center.dotAction H Δ t.val lam then 1 else 0) :
    Nonempty (A ≅ centralProjective H Δ (Center.centralCharacter H Δ lam)
      (Center.dotAction H Δ w.val lam) (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))) := by
  classical
  let χ := Center.centralCharacter H Δ lam
  let η := Center.dotAction H Δ w.val lam
  let J := centralCategoryToO H Δ χ
  let S := orbitSimple H Δ lam w
  letI : Nontrivial (A ⟶ S) := by
    by_contra h
    letI : Subsingleton (A ⟶ S) := not_nontrivial_iff_subsingleton.mp h
    have he : finrank K (A ⟶ S) = 1 := by simpa [S] using hdim w
    rw [finrank_zero_of_subsingleton] at he
    omega
  obtain ⟨q,hq⟩ := exists_ne (0 : A ⟶ S)
  letI : IsSimpleModule (UniversalEnvelopingAlgebra K L) S.obj :=
    Verma.simpleQuotient_isSimple H Δ η
  have hsq : Function.Surjective q.hom.hom := LinearMap.surjective_of_ne_zero (by
    intro h
    apply hq
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext
    exact h)
  letI : (projection H Δ χ).IsLeftAdjoint := (CentralProjectionHom.projectionLeft H Δ χ).isLeftAdjoint
  have hJ : Projective (J.obj A) := (CentralProjectionHom.projectionRight H Δ χ).map_projective A hA
  let C : FiniteLengthProjectiveCover.Cover H Δ (NativeVermaExtensions.simpleObj H Δ η) :=
    { P := J.obj A
      projective := hJ
      q := J.map q
      surjective := hsq
      essential := essential_of_simple_hom_dimensions H Δ lam A w q hq hdim }
  obtain ⟨e,_⟩ := C.unique H Δ (ProjectiveClassification.simpleCover H Δ η)
  exact ⟨J.preimageIso e⟩

/-- At a surviving label, reverse translation takes the target projective
cover to the actual source projective cover. -/
theorem projective_iso (lam mu : H →ₗ[K] K)
    (hd : DominantIntegral H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (w : (rootSystem H).weylGroup)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hw : ¬ IsZero ((translation H Δ lam mu
      (Center.integralWeight_sub H Δ hm (Center.integralWeight_of_dominantIntegral H Δ hd))).obj
      (orbitSimple H Δ lam w))) :
    let ν := Center.dotAction H Δ w.val mu
    let η := Center.dotAction H Δ w.val lam
    let P := centralProjective H Δ (Center.centralCharacter H Δ mu) ν
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
    let P' := centralProjective H Δ (Center.centralCharacter H Δ lam) η
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
    let T' := translation H Δ mu lam
      (Center.integralWeight_sub H Δ (Center.integralWeight_of_dominantIntegral H Δ hd) hm)
    Nonempty (T'.obj P ≅ P') := by
  classical
  let ψ := Center.centralCharacter H Δ mu
  let ν := Center.dotAction H Δ w.val mu
  let hν : Center.centralCharacter H Δ ν = ψ := AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu)
  let P := centralProjective H Δ ψ ν hν
  let T' := translation H Δ mu lam
    (Center.integralWeight_sub H Δ (Center.integralWeight_of_dominantIntegral H Δ hd) hm)
  let A := T'.obj P
  have hA : Projective A := TranslationHomological.translation_projective H Δ mu lam _
    P (centralProjective_projective H Δ ψ ν hν)
  apply projective_iso_of_simple_hom_dimensions H Δ lam A hA w
  intro t
  have hdim : finrank K (A ⟶ orbitSimple H Δ lam t) = if w=t then 1 else 0 :=
    finrank_hom_simple H Δ lam mu hd hm w t hf hw
  refine hdim.trans ?_
  have hEq : (Center.dotAction H Δ w.val lam = Center.dotAction H Δ t.val lam) ↔ w=t :=
    (Weight.dominant_weylDot_injective H Δ hd).eq_iff
  by_cases he : w = t
  · simp only [if_pos he,if_pos (hEq.mpr he)]
  · simp only [if_neg he,if_neg (fun h => he (hEq.mp h))]

end BGG.TranslationReverseProjective
