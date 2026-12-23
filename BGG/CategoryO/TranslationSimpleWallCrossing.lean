import BGG.CategoryO.TranslationSingleWall
import BGG.Verma.SimpleSchur

/-! The Hom spaces at each end of wall crossing a surviving simple. -/
noncomputable section

namespace BGG.TranslationSimpleWallCrossing

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO TranslationFunctors TranslationIntegralEquivalence TranslationReverseVerma
open Weight.RationalWeylDistance Weight.RationalRootBaseTransport Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "U" => UniversalEnvelopingAlgebra K L
set_option maxHeartbeats 3400000

/-- Hom between two actual orbit simples has dimension one precisely at the same highest weight. -/
theorem finrank_hom_orbitSimples (mu : H →ₗ[K] K) (w v : W) :
    finrank K (orbitSimple H Δ mu w ⟶ orbitSimple H Δ mu v) =
      if Center.dotAction H Δ w.val mu = Center.dotAction H Δ v.val mu then 1 else 0 := by
  let E := inclusionHom H Δ (Center.centralCharacter H Δ mu)
    (orbitSimple H Δ mu w) (orbitSimple H Δ mu v)
  refine E.finrank_eq.trans ?_
  let J := centralCategoryToO H Δ (Center.centralCharacter H Δ mu)
  let F : (J.obj (orbitSimple H Δ mu w) ⟶ J.obj (orbitSimple H Δ mu v)) ≃ₗ[K]
      (Verma.SimpleQuotient H Δ (Center.dotAction H Δ w.val mu) →ₗ[U]
        Verma.SimpleQuotient H Δ (Center.dotAction H Δ v.val mu)) :=
    (InducedCategory.homLinearEquiv (R := K)).trans (ModuleCat.homLinearEquiv (S := K))
  exact F.finrank_eq.trans (Verma.finrank_simple_hom H Δ
    (Center.dotAction H Δ w.val mu) (Center.dotAction H Δ v.val mu))

/-- Wall crossing on a surviving simple has a one-dimensional Hom to and from that
same simple, and zero Hom to and from each other simple of the original block. -/
theorem finrank_homs (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm)) (w v : W)
    (hw : ¬ IsZero ((translation H Δ lam mu
      (Center.integralWeight_sub H Δ hm (Center.integralWeight_of_dominantIntegral H Δ hd))).obj
      (orbitSimple H Δ lam w))) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let Z := (TranslationSingleWall.wallCrossing H Δ lam mu hl hm).obj (orbitSimple H Δ lam w)
    finrank K (Z ⟶ orbitSimple H Δ lam v) = (if w = v then 1 else 0) ∧
      finrank K (orbitSimple H Δ lam v ⟶ Z) = (if w = v then 1 else 0) := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let h := Center.integralWeight_sub H Δ hm hl
  let h' := Center.integralWeight_sub H Δ hl hm
  let T := translation H Δ lam mu h
  let T' := translation H Δ mu lam h'
  let X := orbitSimple H Δ lam w
  let Y := orbitSimple H Δ lam v
  let f (a : W) := Center.dotAction H Δ a.val mu
  let a : T' ⊣ T := TranslationAdjunction.adjunction H Δ mu lam h' h
  let b : T ⊣ T' := TranslationAdjunction.adjunction H Δ lam mu h h'
  have hd₁ := (linearAdjointHom (K := K) a (T.obj X) Y).finrank_eq
  have hd₂ := (linearAdjointHom (K := K) b Y (T.obj X)).finrank_eq.symm
  change finrank K (T'.obj (T.obj X) ⟶ Y) = _ ∧ finrank K (Y ⟶ T'.obj (T.obj X)) = _
  rw [hd₁, hd₂]
  by_cases hv : IsZero (T.obj Y)
  · have hne : w ≠ v := fun e => hw (e.symm ▸ hv)
    letI : Subsingleton (T.obj X ⟶ T.obj Y) := ⟨fun g k => hv.eq_of_tgt g k⟩
    letI : Subsingleton (T.obj Y ⟶ T.obj X) := ⟨fun g k => hv.eq_of_src g k⟩
    simp [hne, Module.finrank_zero_of_subsingleton]
  · have getIso (u : W) (hgood : ¬ IsZero (T.obj (orbitSimple H Δ lam u))) :
        Nonempty (T.obj (orbitSimple H Δ lam u) ≅ orbitSimple H Δ mu u) :=
      TranslationWallSurvival.survives_of_bruhat_maximal H Δ _ lam mu hd hm hf u
        ((TranslationWallSurvival.nonzero_iff_bruhat_maximal H Δ _ lam mu hd hm hf u).mp hgood)
    obtain ⟨ex⟩ := getIso w hw
    obtain ⟨ey⟩ := getIso v hv
    have hh : f w = f v ↔ w = v := by
      constructor
      · intro he
        obtain ⟨u,_,hu⟩ := TranslationWallFiber.existsUnique_surviving_label H Δ lam mu hd hm w hf
        exact (hu w ⟨rfl,hw⟩).trans (hu v ⟨he.symm,hv⟩).symm
      · rintro rfl
        rfl
    have hdwv := (Linear.homCongr K ex ey).finrank_eq.trans (finrank_hom_orbitSimples H Δ mu w v)
    have hdvw := (Linear.homCongr K ey ex).finrank_eq.trans (finrank_hom_orbitSimples H Δ mu v w)
    change finrank K (T.obj X ⟶ T.obj Y) = (if w = v then 1 else 0) ∧
      finrank K (T.obj Y ⟶ T.obj X) = (if w = v then 1 else 0)
    change finrank K (T.obj X ⟶ T.obj Y) = (if f w = f v then 1 else 0) at hdwv
    change finrank K (T.obj Y ⟶ T.obj X) = (if f v = f w then 1 else 0) at hdvw
    by_cases he : w = v
    · have he' := hh.mpr he
      exact ⟨by simpa [he, he'] using hdwv, by simpa [he, he'.symm] using hdvw⟩
    · have he' : f w ≠ f v := fun eq => he (hh.mp eq)
      exact ⟨by simpa [he, he'] using hdwv, by simpa [he, Ne.symm he'] using hdvw⟩

/-- There are actual injections and surjections at the ends of wall crossing of a surviving simple. -/
theorem exists_mono_epi (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm)) (w : W)
    (hw : ¬ IsZero ((translation H Δ lam mu
      (Center.integralWeight_sub H Δ hm (Center.integralWeight_of_dominantIntegral H Δ hd))).obj
      (orbitSimple H Δ lam w))) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let X := orbitSimple H Δ lam w
    let Z := (TranslationSingleWall.wallCrossing H Δ lam mu hl hm).obj X
    (∃ i : X ⟶ Z, Mono i) ∧ (∃ p : Z ⟶ X, Epi p) := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let X := orbitSimple H Δ lam w
  let Z := (TranslationSingleWall.wallCrossing H Δ lam mu hl hm).obj X
  have h : finrank K (Z ⟶ X) = 1 ∧ finrank K (X ⟶ Z) = 1 := by
    simpa only [ite_true] using finrank_homs H Δ lam mu hd hm hf w w hw
  have exists_map {C : Type u} [AddCommGroup C] [Module K C]
      (h : finrank K C = 1) : ∃ x : C, x ≠ 0 := by
    by_contra hn
    letI : Subsingleton C := subsingleton_of_forall_eq 0 (fun x => by
      by_contra hx
      exact hn ⟨x,hx⟩)
    rw [Module.finrank_zero_of_subsingleton] at h
    omega
  obtain ⟨i,hi⟩ := exists_map h.2
  obtain ⟨p,hp⟩ := exists_map h.1
  letI : IsSimpleModule U X.obj := Verma.simpleQuotient_isSimple H Δ (Center.dotAction H Δ w.val lam)
  have hi' : i.hom.hom ≠ 0 := by
    intro e
    apply hi
    apply ObjectProperty.hom_ext
    exact ModuleCat.hom_ext e
  have hp' : p.hom.hom ≠ 0 := by
    intro e
    apply hp
    apply ObjectProperty.hom_ext
    exact ModuleCat.hom_ext e
  exact ⟨⟨i,(centralCategory_mono_iff_injective H Δ _ i).2 (LinearMap.injective_of_ne_zero hi')⟩,
         ⟨p,(centralCategory_epi_iff_surjective H Δ _ p).2 (LinearMap.surjective_of_ne_zero hp')⟩⟩

end BGG.TranslationSimpleWallCrossing
