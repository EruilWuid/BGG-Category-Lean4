import BGG.CategoryO.TranslationIntegralEquivalence
import BGG.Verma.BGGNecessity
import BGG.Verma.VermaResolutionNonzero
import BGG.Weight.DominantDotBruhat

/-! A strictly lower embedded Verma with the same translated label forces vanishing. -/
noncomputable section
namespace BGG.TranslationWallVanish
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open TranslationFunctors TranslationVermaFiltration
open Weight.RationalWeylDistance Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 2200000

/-- An injective endomorphism of an actual Verma object in a central block is surjective. -/
private theorem epi_of_verma_endo_mono
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (μ : H →ₗ[K] K) (hμ : Center.centralCharacter H Δ μ = χ)
    (f : blockVerma H Δ χ μ hμ ⟶ blockVerma H Δ χ μ hμ) [Mono f] : Epi f := by
  let I := centralCategoryInclusion H Δ χ
  have hi : Function.Injective f.hom.hom := (ModuleCat.mono_iff_injective (I.map f)).mp inferInstance
  obtain ⟨c,hc,_⟩ := Verma.endomorphism_eq_scalar H Δ μ f.hom.hom
  have hc₀ : c ≠ 0 := by
    intro h
    have hz : f.hom.hom (Verma.generator H Δ μ) = f.hom.hom 0 := by
      rw [hc,h,zero_smul] <;> rfl
    exact Verma.generator_ne_zero H Δ μ (hi hz)
  apply I.epi_of_epi_map
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro x
  refine ⟨c⁻¹ • x,?_⟩
  change f.hom.hom (c⁻¹ • x) = x
  rw [hc]
  change c • c⁻¹ • x = x
  rw [smul_smul, mul_inv_cancel₀ hc₀, one_smul]

/-- A strict strong-linkage step with equal translated labels kills the source simple
once the two actual Verma translations are identified. -/
theorem isZero_of_collapsed_linkage
    (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
    (w v : (rootSystem H).weylGroup)
    (h₀ : Center.dotAction H Δ v.val lam ≠ Center.dotAction H Δ w.val lam)
    (hlink : Verma.StrongLinkage H Δ (Center.dotAction H Δ v.val lam) (Center.dotAction H Δ w.val lam))
    (he : Center.dotAction H Δ v.val mu = Center.dotAction H Δ w.val mu)
    (hforward : ∀ z : (rootSystem H).weylGroup, Nonempty
      ((translation H Δ lam mu h).obj (orbitVerma H Δ lam z) ≅ orbitVerma H Δ mu z)) :
    IsZero ((translation H Δ lam mu h).obj (TranslationIntegralEquivalence.orbitSimple H Δ lam w)) := by
  classical
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let η := Center.dotAction H Δ w.val lam
  let ξ := Center.dotAction H Δ v.val lam
  let ν := Center.dotAction H Δ w.val mu
  let hη : Center.centralCharacter H Δ η = χ := AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam)
  let hξ : Center.centralCharacter H Δ ξ = χ := AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v lam)
  let hν : Center.centralCharacter H Δ ν = ψ := AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu)
  let W := blockVerma H Δ χ η hη
  let V := blockVerma H Δ χ ξ hξ
  let S := TranslationIntegralEquivalence.orbitSimple H Δ lam w
  let A := blockVerma H Δ ψ ν hν
  let A' := blockVerma H Δ ψ (Center.dotAction H Δ v.val mu)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v mu))
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T := translation H Δ lam mu h
  letI : T.IsLeftAdjoint := (TranslationAdjunction.adjunction H Δ lam mu h h').isLeftAdjoint
  letI : T.IsRightAdjoint := (TranslationAdjunction.adjunction H Δ mu lam h' h).isRightAdjoint
  obtain ⟨f,hinj⟩ := (Verma.embeds_iff_strongLinkage H Δ η ξ).mpr hlink
  let i : V ⟶ W := ObjectProperty.homMk (ModuleCat.ofHom f)
  let q : W ⟶ S := ObjectProperty.homMk (ModuleCat.ofHom (Verma.maximalSubmodule H Δ η).mkQ)
  let I := centralCategoryInclusion H Δ χ
  letI : Mono i := I.mono_of_mono_map ((ModuleCat.mono_iff_injective _).mpr hinj)
  letI : Epi q := I.epi_of_epi_map ((ModuleCat.epi_iff_surjective _).mpr
    (Verma.maximalSubmodule H Δ η).mkQ_surjective)
  have hzero : i ≫ q = 0 := by
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (VermaResolution.range_le_maximal_of_ne H Δ
        h₀ f ⟨x,rfl⟩)
  obtain ⟨ew⟩ := hforward w
  obtain ⟨ev⟩ := hforward v
  have ha : A'.obj = A.obj := congrArg (fun x => ModuleCat.of _ (Verma.Space H Δ x)) he
  have eqBlock {X Y : CentralCategory H Δ ψ} (h : X.obj = Y.obj) : X = Y := by
    cases X
    cases Y
    cases h
    rfl
  have ha' : A' = A := eqBlock ha
  let e₁ : T.obj V ≅ A := ev ≪≫ eqToIso ha'
  let e₂ : T.obj W ≅ A := ew
  let a : A ⟶ A := e₁.inv ≫ T.map i ≫ e₂.hom
  letI : Mono a := by dsimp only [a]; infer_instance
  letI : Epi a := epi_of_verma_endo_mono H Δ ψ ν hν a
  letI : Epi (T.map i) := by
    have eq : T.map i = e₁.hom ≫ a ≫ e₂.inv := by simp [a,Category.assoc]
    rw [eq]
    infer_instance
  have ht : T.map i ≫ T.map q = 0 := by
    rw [← Functor.map_comp,hzero,Functor.map_zero]
  have hq : T.map q = 0 := (cancel_epi (T.map i)).mp (by simpa only [comp_zero] using ht)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi (T.map q)).mp
  rw [Category.comp_id, comp_zero, hq]

/-- For a dominant integral source, a strict increase in Bruhat order with the
same singular target label kills the simple at the lower source label. -/
theorem isZero_of_collapsed_bruhat
    (B : (rationalPairing H).Base) (lam mu : H →ₗ[K] K)
    (hd : DominantIntegral H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) B
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (w v : (rootSystem H).weylGroup) (hbr : Weight.WeylBruhatLE H Δ w v) (hne : w ≠ v)
    (he : Center.dotAction H Δ v.val mu = Center.dotAction H Δ w.val mu) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let S := TranslationIntegralEquivalence.orbitSimple H Δ lam w
    IsZero ((translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)).obj S) := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  exact isZero_of_collapsed_linkage H Δ lam mu (Center.integralWeight_sub H Δ hm hl) w v
    (fun h => hne ((Weight.dominant_weylDot_injective H Δ hd h).symm))
    ((Weight.dominant_strongLinkage_iff_weylBruhatLE H Δ hd v w).mpr hbr) he
    (TranslationIntegralFacet.translated_verma H Δ B lam mu hl hm hf)

end BGG.TranslationWallVanish
