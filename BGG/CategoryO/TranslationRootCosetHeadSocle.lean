import BGG.CategoryO.TranslationRootCosetReverseSimple
import Mathlib.RingTheory.Jacobson.Radical

/-! Actual heads and socles of reverse translations of simples across relative faces. -/

noncomputable section

namespace BGG.TranslationRootCosetReverseSimple

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationRootCosetProjective
open TranslationReverseProjective Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

/-- The diagonal Hom data give the actual module head by the essential simple quotient. -/
theorem head_of_hom_dimensions (lam : H →ₗ[K] K)
    (A : CentralCategory H Δ (Center.centralCharacter H Δ lam)) (w : W)
    (q : A ⟶ orbitSimple H Δ lam w) (hq : Epi q)
    (h : ∀ t : W, finrank K (A ⟶ orbitSimple H Δ lam t) =
      if Center.dotAction H Δ w.val lam=Center.dotAction H Δ t.val lam then 1 else 0) :
    Nonempty ((A.obj ⧸ Module.jacobson U A.obj) ≃ₗ[U] (orbitSimple H Δ lam w).obj) ∧
      ModuleIndecomposable U A.obj := by
  let S := orbitSimple H Δ lam w
  let η := Center.dotAction H Δ w.val lam
  letI : IsSimpleModule U S.obj := Verma.simpleQuotient_isSimple H Δ η
  letI : Nontrivial S.obj := IsSimpleModule.nontrivial U S.obj
  have hsurj : Function.Surjective q.hom.hom := (centralCategory_epi_iff_surjective H Δ _ q).mp hq
  have hne : q≠0 := by
    intro hz
    obtain ⟨v,hv⟩ := hsurj (Verma.simpleGenerator H Δ η)
    rw [hz] at hv
    exact Verma.simpleGenerator_ne_zero H Δ η hv.symm
  let J := centralCategoryToO H Δ (Center.centralCharacter H Δ lam)
  have hess := essential_of_simple_hom_dimensions H Δ lam A w q hne h
  have hQ : IsCoatom q.hom.hom.ker := LinearMap.isCoatom_ker_of_surjective hsurj
  have hmax (T : Submodule U A.obj) (hT : IsCoatom T) : T = q.hom.hom.ker := by
    have hz : q.hom.hom.comp T.subtype = 0 := by
      by_contra hn
      have hs : Function.Surjective (q.hom.hom.comp T.subtype) :=
        LinearMap.surjective_of_ne_zero hn
      exact hT.ne_top (hess T hs)
    have ht : T ≤ q.hom.hom.ker := by
      intro v hv
      exact LinearMap.congr_fun hz ⟨v,hv⟩
    exact ((hT.le_iff_eq hQ.ne_top).mp ht).symm
  have hrad : Module.jacobson U A.obj = q.hom.hom.ker :=
    le_antisymm (sInf_le hQ) (le_sInf fun T hT => le_of_eq (hmax T hT).symm)
  refine ⟨?_,hsurj.nontrivial,?_⟩
  · rw [hrad]
    exact ⟨q.hom.hom.quotKerEquivOfSurjective hsurj⟩
  let hO : IsInCategoryO K L H (nPos H Δ) A.obj := A.property.1
  letI : IsNoetherianRing U := enveloping_isNoetherianRing
  letI : IsNoetherian U A.obj := (isFiniteLength_iff_isNoetherian_isArtinian.mp (hO.isFiniteLength H Δ)).1
  intro T R hTR
  by_cases hT : T=⊤
  · exact Or.inr (eq_bot_of_top_isCompl (hT ▸ hTR))
  by_cases hR : R=⊤
  · exact Or.inl (eq_bot_of_isCompl_top (hR ▸ hTR))
  obtain ⟨T',hT',hTT'⟩ := (eq_top_or_exists_le_coatom T).resolve_left hT
  obtain ⟨R',hR',hRR'⟩ := (eq_top_or_exists_le_coatom R).resolve_left hR
  rw [hmax T' hT'] at hTT'
  rw [hmax R' hR'] at hRR'
  exact (hQ.ne_top (top_unique (hTR.sup_eq_top ▸ sup_le hTT' hRR'))).elim

/-- The diagonal Hom data identify the actual socle as the image of the surviving simple. -/
theorem socle_of_hom_dimensions (lam : H →ₗ[K] K)
    (A : CentralCategory H Δ (Center.centralCharacter H Δ lam)) (w : W)
    (i : orbitSimple H Δ lam w ⟶ A) (hi : Mono i)
    (h : ∀ t : W, finrank K (orbitSimple H Δ lam t ⟶ A) =
      if Center.dotAction H Δ w.val lam=Center.dotAction H Δ t.val lam then 1 else 0) :
    Nonempty ((↥(sSup {T : Submodule U A.obj | IsAtom T})) ≃ₗ[U] (orbitSimple H Δ lam w).obj) := by
  let χ := Center.centralCharacter H Δ lam
  let S := orbitSimple H Δ lam w
  let η := Center.dotAction H Δ w.val lam
  letI : IsSimpleModule U S.obj := Verma.simpleQuotient_isSimple H Δ η
  have hinj := (centralCategory_mono_iff_injective H Δ χ i).mp hi
  have hi0 : i ≠ 0 := by
    intro he
    apply Verma.simpleGenerator_ne_zero H Δ η
    apply hinj
    rw [he]
    rfl
  let e := LinearEquiv.ofInjective i.hom.hom hinj
  have ha : IsAtom i.hom.hom.range := isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr e.symm)
  have hAtom (T : Submodule U A.obj) (hT : IsAtom T) : T = i.hom.hom.range := by
    let D : CentralCategory H Δ χ := ⟨ModuleCat.of U T,centralBlockProperty_submodule H Δ χ _ A.property T⟩
    obtain ⟨t,⟨d⟩⟩ := simple_is_orbit H Δ lam D (isSimpleModule_iff_isAtom.mpr hT)
    let q : D ⟶ A := ObjectProperty.homMk (ModuleCat.ofHom T.subtype)
    let r : orbitSimple H Δ lam t ⟶ A := d.inv ≫ q
    letI : Mono q := (centralCategory_mono_iff_injective H Δ χ q).mpr T.subtype_injective
    have rmono : Mono r := by(dsimp only [r]; infer_instance)
    have hr : r ≠ 0 := by
      intro he
      apply Verma.simpleGenerator_ne_zero H Δ (Center.dotAction H Δ t.val lam)
      apply (centralCategory_mono_iff_injective H Δ χ r).mp rmono
      rw [he]
      rfl
    have he : η = Center.dotAction H Δ t.val lam := by
      by_contra hn
      letI := centralCategory_hom_finite H Δ χ (orbitSimple H Δ lam t) A
      have hz := h t
      change finrank K (orbitSimple H Δ lam t ⟶ A) = (if η=Center.dotAction H Δ t.val lam then 1 else 0) at hz
      rw [if_neg hn] at hz
      exact hr (@Subsingleton.elim _ (Module.finrank_zero_iff.mp hz) _ _)
    have hIso : Nonempty (S ≅ D) := ⟨eqToIso (orbitSimple_eq_of_weight H Δ lam w t he) ≪≫ d.symm⟩
    obtain ⟨a⟩ := hIso
    let r' : S ⟶ A := a.hom ≫ q
    have h₁ := h w
    change finrank K (S ⟶ A) = (if η=η then 1 else 0) at h₁
    rw [if_pos rfl] at h₁
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one h₁ hi0 r'
    have hrange : r'.hom.hom.range = T := by
      have hs : Function.Surjective a.hom.hom.hom :=
        (centralCategory_epi_iff_surjective H Δ χ a.hom).mp inferInstance
      change LinearMap.range (T.subtype.comp a.hom.hom.hom) = T
      rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr hs,Submodule.map_top,Submodule.range_subtype]
    have hle : T ≤ i.hom.hom.range := by
      intro v hv
      rw [← hrange] at hv
      obtain ⟨x,rfl⟩ := hv
      have hcx := congrArg (fun f : S ⟶ A => f.hom.hom x) hc
      change (algebraMap K U c) • i.hom.hom x = r'.hom.hom x at hcx
      rw [← hcx]
      exact (i.hom.hom.range).smul_mem _ (LinearMap.mem_range_self i.hom.hom x)
    exact (ha.le_iff_eq hT.ne_bot).mp hle
  have he : sSup {T : Submodule U A.obj | IsAtom T} = i.hom.hom.range :=
    le_antisymm (sSup_le fun t ht => le_of_eq (hAtom t ht)) (le_sSup ha)
  rw [he]
  exact ⟨e.symm⟩

/-- The reversed simple has just the surviving simple as its head and its socle,
and is indecomposable, including nonintegral and singular compatible pairs. -/
theorem head_and_socle (B : (rationalPairing H).Base) (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (system H (lam+ρ)).Base)
    (hf : InFace H Δ lam mu C) (g : rootCosetStabilizer H (lam+ρ)) (hg : upperWalls H Δ lam mu g) :
    let w := label H Δ lam g
    let Z := (translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)).obj
      (orbitSimple H Δ mu w)
    let S := orbitSimple H Δ lam w
    Nonempty ((Z.obj ⧸ Module.jacobson U Z.obj) ≃ₗ[U] S.obj) ∧
      Nonempty ((↥(sSup {T : Submodule U Z.obj | IsAtom T})) ≃ₗ[U] S.obj) ∧
      ModuleIndecomposable U Z.obj := by
  obtain ⟨⟨i,hi⟩,⟨q,hq⟩⟩ := exists_mono_epi H Δ lam mu B h C hf g hg
  obtain ⟨hh,ha⟩ := head_of_hom_dimensions H Δ lam _ (label H Δ lam g) q hq
    (fun t => (finrank_homs H Δ lam mu B h C hf g hg t).1)
  refine ⟨hh,?_,ha⟩
  exact socle_of_hom_dimensions H Δ lam _ (label H Δ lam g) i hi
    (fun t => (finrank_homs H Δ lam mu B h C hf g hg t).2)

end BGG.TranslationRootCosetReverseSimple

