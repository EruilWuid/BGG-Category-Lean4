import BGG.CategoryO.TranslationSimpleWallCrossing
import Mathlib.RingTheory.Jacobson.Radical

/-! The head and socle of a surviving wall-crossed simple, as actual modules. -/
noncomputable section

namespace BGG.TranslationWallHeadSocle

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO TranslationFunctors TranslationIntegralEquivalence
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

private theorem hom_finrank_ne_zero (lam : H →ₗ[K] K)
    {A B : CentralCategory H Δ (Center.centralCharacter H Δ lam)}
    (f : A ⟶ B) (hf : f ≠ 0) : finrank K (A ⟶ B) ≠ 0 := by
  letI := centralCategory_hom_finite H Δ (Center.centralCharacter H Δ lam) A B
  intro h
  letI : Subsingleton (A ⟶ B) := Module.finrank_zero_iff.mp h
  exact hf (Subsingleton.elim _ _)

private theorem smul_hom_apply (lam : H →ₗ[K] K)
    {A B : CentralCategory H Δ (Center.centralCharacter H Δ lam)}
    (c : K) (f : A ⟶ B) (x : A.obj) : (c • f).hom.hom x = c • f.hom.hom x :=
  algebraMap_smul U c _

private theorem epi_ne_zero (lam : H →ₗ[K] K)
    {A B : CentralCategory H Δ (Center.centralCharacter H Δ lam)} [Nontrivial B.obj]
    (f : A ⟶ B) (hf : Epi f) : f ≠ 0 := by
  intro h
  obtain ⟨y,hy⟩ := exists_ne (0 : B.obj)
  obtain ⟨x,hx⟩ := (centralCategory_epi_iff_surjective H Δ _ f).mp hf y
  exact hy (by simpa [h] using hx.symm)

private theorem mono_ne_zero (lam : H →ₗ[K] K)
    {A B : CentralCategory H Δ (Center.centralCharacter H Δ lam)} [Nontrivial A.obj]
    (f : A ⟶ B) (hf : Mono f) : f ≠ 0 := by
  intro h
  obtain ⟨x,hx⟩ := exists_ne (0 : A.obj)
  apply hx
  apply (centralCategory_mono_iff_injective H Δ _ f).mp hf
  simp [h]

private theorem head_of_hom_dimensions (lam : H →ₗ[K] K)
    (A : CentralCategory H Δ (Center.centralCharacter H Δ lam)) (w : W)
    (p : A ⟶ orbitSimple H Δ lam w) (hp : Epi p)
    (h : ∀ v : W, finrank K (A ⟶ orbitSimple H Δ lam v) = if w = v then 1 else 0) :
    Nonempty ((A.obj ⧸ Module.jacobson U A.obj) ≃ₗ[U] (orbitSimple H Δ lam w).obj) := by
  let X := orbitSimple H Δ lam w
  letI : IsSimpleModule U X.obj := Verma.simpleQuotient_isSimple H Δ (Center.dotAction H Δ w.val lam)
  letI : Nontrivial X.obj := IsSimpleModule.nontrivial U X.obj
  have hsurj : Function.Surjective p.hom.hom := (centralCategory_epi_iff_surjective H Δ _ p).mp hp
  have hk : IsCoatom p.hom.hom.ker := LinearMap.isCoatom_ker_of_surjective hsurj
  have hmax (Q : Submodule U A.obj) (hQ : IsCoatom Q) : Q = p.hom.hom.ker := by
    let D : CentralCategory H Δ (Center.centralCharacter H Δ lam) := ⟨ModuleCat.of U (A.obj ⧸ Q),
      centralBlockProperty_quotient H Δ _ A.obj A.property Q⟩
    obtain ⟨v,⟨e⟩⟩ := simple_is_orbit H Δ lam D (isSimpleModule_iff_isCoatom.mpr hQ)
    let q : A ⟶ D := ObjectProperty.homMk (ModuleCat.ofHom Q.mkQ)
    let r : A ⟶ orbitSimple H Δ lam v := q ≫ e.hom
    letI : Epi q := (centralCategory_epi_iff_surjective H Δ _ q).mpr Q.mkQ_surjective
    letI : Nontrivial (orbitSimple H Δ lam v).obj := by
      letI : IsSimpleModule U (orbitSimple H Δ lam v).obj :=
        Verma.simpleQuotient_isSimple H Δ (Center.dotAction H Δ v.val lam)
      exact IsSimpleModule.nontrivial U _
    have hr : r ≠ 0 := epi_ne_zero H Δ lam r (by dsimp only [r]; infer_instance)
    have hv : w = v := by
      by_contra hn
      exact hom_finrank_ne_zero H Δ lam r hr (by simpa [hn] using h v)
    subst v
    have hd : finrank K (A ⟶ X) = 1 := by simpa using h w
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hd (epi_ne_zero H Δ lam p hp) r
    have hcn : c ≠ 0 := fun hz => hr (by simpa only [hz,zero_smul] using hc.symm)
    have heinj : Function.Injective e.hom.hom.hom :=
      (centralCategory_mono_iff_injective H Δ _ e.hom).mp inferInstance
    ext x
    have hrzero : r.hom.hom x = 0 ↔ x ∈ Q := by
      change e.hom.hom.hom (Q.mkQ x) = 0 ↔ _
      constructor
      · intro hx
        exact (Submodule.Quotient.mk_eq_zero Q).mp (heinj (hx.trans (map_zero _).symm))
      · intro hx
        have hz : Q.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr hx
        rw [hz, map_zero]
    rw [LinearMap.mem_ker, ← hrzero, ← hc, smul_hom_apply H Δ lam]
    simp [hcn]
  have hrad : Module.jacobson U A.obj = p.hom.hom.ker := by
    unfold Module.jacobson
    exact le_antisymm (sInf_le hk) (le_sInf fun Q hQ => le_of_eq (hmax Q hQ).symm)
  rw [hrad]
  exact ⟨p.hom.hom.quotKerEquivOfSurjective hsurj⟩

private theorem socle_of_hom_dimensions (lam : H →ₗ[K] K)
    (A : CentralCategory H Δ (Center.centralCharacter H Δ lam)) (w : W)
    (i : orbitSimple H Δ lam w ⟶ A) (hi : Mono i)
    (h : ∀ v : W, finrank K (orbitSimple H Δ lam v ⟶ A) = if w = v then 1 else 0) :
    Nonempty ((↥(sSup {Q : Submodule U A.obj | IsAtom Q})) ≃ₗ[U] (orbitSimple H Δ lam w).obj) ∧
      ModuleIndecomposable U A.obj := by
  let X := orbitSimple H Δ lam w
  letI : IsSimpleModule U X.obj := Verma.simpleQuotient_isSimple H Δ (Center.dotAction H Δ w.val lam)
  letI : Nontrivial X.obj := IsSimpleModule.nontrivial U X.obj
  have hinj : Function.Injective i.hom.hom := (centralCategory_mono_iff_injective H Δ _ i).mp hi
  let eRange := LinearEquiv.ofInjective i.hom.hom hinj
  have ha : IsAtom i.hom.hom.range := isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr eRange.symm)
  have hatom (Q : Submodule U A.obj) (hQ : IsAtom Q) : Q = i.hom.hom.range := by
    let D : CentralCategory H Δ (Center.centralCharacter H Δ lam) := ⟨ModuleCat.of U Q,
      centralBlockProperty_submodule H Δ _ A.obj A.property Q⟩
    obtain ⟨v,⟨e⟩⟩ := simple_is_orbit H Δ lam D (isSimpleModule_iff_isAtom.mpr hQ)
    let q : D ⟶ A := ObjectProperty.homMk (ModuleCat.ofHom Q.subtype)
    let r : orbitSimple H Δ lam v ⟶ A := e.inv ≫ q
    letI : Mono q := (centralCategory_mono_iff_injective H Δ _ q).mpr Q.subtype_injective
    letI : Nontrivial (orbitSimple H Δ lam v).obj := by
      letI : IsSimpleModule U (orbitSimple H Δ lam v).obj :=
        Verma.simpleQuotient_isSimple H Δ (Center.dotAction H Δ v.val lam)
      exact IsSimpleModule.nontrivial U _
    have hr : r ≠ 0 := mono_ne_zero H Δ lam r (by dsimp only [r]; infer_instance)
    have hv : w = v := by
      by_contra hn
      exact hom_finrank_ne_zero H Δ lam r hr (by simpa [hn] using h v)
    subst v
    have hd : finrank K (X ⟶ A) = 1 := by simpa using h w
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hd (mono_ne_zero H Δ lam i hi) r
    have hcn : c ≠ 0 := fun hz => hr (by simpa only [hz,zero_smul] using hc.symm)
    have hepi : Function.Surjective e.inv.hom.hom := (centralCategory_epi_iff_surjective H Δ _ e.inv).mp inferInstance
    have hrange : r.hom.hom.range = Q := by
      change LinearMap.range (Q.subtype.comp e.inv.hom.hom) = Q
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hepi, Submodule.map_top, Submodule.range_subtype]
    rw [← hrange, ← hc]
    ext y
    change (∃ x : X.obj, (c • i).hom.hom x = y) ↔ ∃ x : X.obj, i.hom.hom x = y
    simp only [smul_hom_apply H Δ lam]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨c • x, ((i.hom.hom.restrictScalars K).map_smul c x).trans hx⟩
    · rintro ⟨x,hx⟩
      refine ⟨c⁻¹ • x, ?_⟩
      change c • (i.hom.hom.restrictScalars K) (c⁻¹ • x) = y
      rw [map_smul, smul_inv_smul₀ hcn]
      exact hx
  have hs : sSup {Q : Submodule U A.obj | IsAtom Q} = i.hom.hom.range :=
    le_antisymm (sSup_le fun Q hQ => le_of_eq (hatom Q hQ)) (le_sSup ha)
  refine ⟨?_, ?_⟩
  · rw [hs]
    exact ⟨eRange.symm⟩
  · obtain ⟨x,hx⟩ := exists_ne (0 : X.obj)
    refine ⟨⟨⟨i.hom x, i.hom 0, fun h => hx (hinj h)⟩⟩, ?_⟩
    have hO : IsInCategoryO K L H (nPos H Δ) A.obj := A.property.1
    letI : IsArtinian U A.obj := (isFiniteLength_iff_isNoetherian_isArtinian.mp (hO.isFiniteLength H Δ)).2
    intro P Q hPQ
    by_contra! hn
    obtain ⟨S,hS,hSP⟩ := (eq_bot_or_exists_atom_le P).resolve_left hn.1
    obtain ⟨T,hT,hTQ⟩ := (eq_bot_or_exists_atom_le Q).resolve_left hn.2
    rw [hatom S hS] at hSP
    rw [hatom T hT] at hTQ
    exact ha.ne_bot (le_bot_iff.mp ((le_inf hSP hTQ).trans_eq hPQ.inf_eq_bot))

/-- The head and socle of a surviving wall-crossed simple are both isomorphic
to the starting simple, and the wall-crossed object is indecomposable. -/
theorem head_and_socle (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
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
    Nonempty ((Z.obj ⧸ Module.jacobson U Z.obj) ≃ₗ[U] X.obj) ∧
      Nonempty ((↥(sSup {Q : Submodule U Z.obj | IsAtom Q})) ≃ₗ[U] X.obj) ∧
      ModuleIndecomposable U Z.obj := by
  obtain ⟨⟨i,hi⟩,⟨p,hp⟩⟩ := TranslationSimpleWallCrossing.exists_mono_epi H Δ lam mu hd hm hf w hw
  exact ⟨head_of_hom_dimensions H Δ lam _ w p hp
      (fun v => (TranslationSimpleWallCrossing.finrank_homs H Δ lam mu hd hm hf w v hw).1),
    socle_of_hom_dimensions H Δ lam _ w i hi
      (fun v => (TranslationSimpleWallCrossing.finrank_homs H Δ lam mu hd hm hf w v hw).2)⟩

/-- Wall crossing preserves the self-duality of the orbit simple. -/
theorem self_dual (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
    (lam mu : H →ₗ[K] K) (hl : Center.IntegralWeight H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (w : W) :
    let Z := (TranslationSingleWall.wallCrossing H Δ lam mu hl hm).obj (orbitSimple H Δ lam w)
    Nonempty ((CentralDuality.blockFunctor H Δ τ hτ (Center.centralCharacter H Δ lam)).obj
      (Opposite.op Z) ≅ Z) := by
  let χ := Center.centralCharacter H Δ lam
  let X := orbitSimple H Δ lam w
  let D := CentralDuality.blockFunctor H Δ τ hτ χ
  let J := centralCategoryToO H Δ χ
  let h := Center.integralWeight_sub H Δ hm hl
  let hr := Center.integralWeight_sub H Δ hl hm
  let T := translation H Δ lam mu h
  let T' := translation H Δ mu lam hr
  let e : D.obj (Opposite.op X) ≅ X := J.preimageIso
    (StandardFiltrationCriterion.simpleDualIso H Δ τ hτ (Center.dotAction H Δ w.val lam))
  let forward := (TranslationDuality.translationDualIso H Δ τ hτ lam mu h).app (Opposite.op X)
  let reverse := (TranslationDuality.translationDualIso H Δ τ hτ mu lam hr).app (Opposite.op (T.obj X))
  exact ⟨reverse.symm ≪≫ T'.mapIso forward.symm ≪≫ T'.mapIso (T.mapIso e)⟩

end BGG.TranslationWallHeadSocle
