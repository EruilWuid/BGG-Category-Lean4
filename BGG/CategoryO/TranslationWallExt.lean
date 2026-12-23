import BGG.CategoryO.TranslationWallHeadSocle
import BGG.CategoryO.ExtHomBoundary
import BGG.CategoryO.VermaHigherExtBounds
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! The actual connecting map for a killed simple and the radical of a wall-crossed simple. -/
noncomputable section
namespace BGG.TranslationWallExt
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO TranslationFunctors TranslationIntegralEquivalence
open Weight.RationalWeylDistance Weight.RationalRootBaseTransport Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
attribute [local instance] VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt
set_option maxHeartbeats 3600000

/-- Derived adjunction gives ambient Ext vanishing to every simple killed by forward translation,
for arbitrary compatible highest weights. -/
theorem ext_subsingleton_of_compatible_forward_isZero (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam))
    (A : CentralCategory H Δ (Center.centralCharacter H Δ mu)) (v : W)
    (hv : IsZero ((translation H Δ lam mu h).obj
      (orbitSimple H Δ lam v))) (n : ℕ) :
    let R := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    let J := centralCategoryToO H Δ (Center.centralCharacter H Δ lam)
    Subsingleton (Ext (J.obj (R.obj A)) (J.obj (orbitSimple H Δ lam v)) n) := by
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let hr := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T := translation H Δ lam mu h
  let R := translation H Δ mu lam hr
  let J := centralCategoryToO H Δ χ
  let P := projection H Δ χ
  let X := orbitSimple H Δ lam v
  let a : R ⊣ T := TranslationAdjunction.adjunction H Δ mu lam hr h
  let b : T ⊣ R := TranslationAdjunction.adjunction H Δ lam mu h hr
  let c : J ⊣ P := CentralProjectionHom.projectionRight H Δ χ
  let d : P ⊣ J := CentralProjectionHom.projectionLeft H Δ χ
  letI : R.IsLeftAdjoint := a.isLeftAdjoint
  letI : T.IsRightAdjoint := a.isRightAdjoint
  letI : R.IsRightAdjoint := b.isRightAdjoint
  letI : T.IsLeftAdjoint := b.isLeftAdjoint
  letI : J.IsLeftAdjoint := c.isLeftAdjoint
  letI : P.IsRightAdjoint := c.isRightAdjoint
  letI : J.IsRightAdjoint := d.isRightAdjoint
  letI : P.IsLeftAdjoint := d.isLeftAdjoint
  letI : J.Additive := { map_add := rfl }
  letI : P.Additive := { map_add := rfl }
  letI : HasExt.{u} (CentralCategory H Δ ψ) := hasExt_of_enoughProjectives.{u} _
  let e : P.obj (J.obj X) ≅ X := asIso (d.counit.app X)
  have hzero : IsZero (T.obj (P.obj (J.obj X))) := hv.of_iso (T.mapIso e)
  let E : Ext (J.obj (R.obj A)) (J.obj X) n ≃+ Ext A (T.obj (P.obj (J.obj X))) n := (a.comp c).extEquiv
  letI : Subsingleton (Ext A (T.obj (P.obj (J.obj X))) n) := by
    apply subsingleton_of_forall_eq 0
    intro z
    rw [← z.comp_mk₀_id, hzero.eq_of_tgt (𝟙 _) 0, Ext.mk₀_zero, Ext.comp_zero]
  exact E.injective.subsingleton

/-- The integral version uses the same compatible-pair derived adjunction. -/
theorem ext_subsingleton_of_forward_isZero (lam mu : H →ₗ[K] K)
    (hl : Center.IntegralWeight H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (A : CentralCategory H Δ (Center.centralCharacter H Δ mu)) (v : W)
    (hv : IsZero ((translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)).obj
      (orbitSimple H Δ lam v))) (n : ℕ) :
    let R := translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)
    let J := centralCategoryToO H Δ (Center.centralCharacter H Δ lam)
    Subsingleton (Ext (J.obj (R.obj A)) (J.obj (orbitSimple H Δ lam v)) n) :=
  ext_subsingleton_of_compatible_forward_isZero H Δ lam mu
    (Center.integralWeight_sub H Δ hm hl) A v hv n

/-- Humphreys 7.14(g), the Ext-one and radical Hom equivalence for a killed simple. -/
theorem extOne_equiv_radicalHom (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm)) (w v : W)
    (hw : ¬ IsZero ((translation H Δ lam mu
      (Center.integralWeight_sub H Δ hm (Center.integralWeight_of_dominantIntegral H Δ hd))).obj
      (orbitSimple H Δ lam w)))
    (hv : IsZero ((translation H Δ lam mu
      (Center.integralWeight_sub H Δ hm (Center.integralWeight_of_dominantIntegral H Δ hd))).obj
      (orbitSimple H Δ lam v))) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let J := centralCategoryToO H Δ (Center.centralCharacter H Δ lam)
    let X := orbitSimple H Δ lam w
    let Y := orbitSimple H Δ lam v
    let Z := (TranslationSingleWall.wallCrossing H Δ lam mu hl hm).obj X
    Nonempty (Ext (J.obj X) (J.obj Y) 1 ≃ₗ[K] (Module.jacobson U Z.obj →ₗ[U] Y.obj)) := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let J := centralCategoryToO H Δ (Center.centralCharacter H Δ lam)
  let X := orbitSimple H Δ lam w
  let Y := orbitSimple H Δ lam v
  let T := translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)
  let Z := (TranslationSingleWall.wallCrossing H Δ lam mu hl hm).obj X
  let Q : Submodule U Z.obj := Module.jacobson U Z.obj
  obtain ⟨e⟩ := (TranslationWallHeadSocle.head_and_socle H Δ lam mu hd hm hf w hw).1
  let e' : (Z.obj ⧸ Q) ≃ₗ[U] X.obj := e
  letI : IsNoetherianRing U := enveloping_isNoetherianRing
  have hO : IsInCategoryO K L H (nPos H Δ) Z.obj := Z.property.1
  have hB : IsInCategoryO K L H (nPos H Δ) Q := hO.submodule Q
  let B : CategoryO.{u,u,u} K L H (nPos H Δ) := ⟨ModuleCat.of U Q, categoryOProperty_of_isInCategoryO H Δ hB⟩
  let f : B ⟶ J.obj Z := ObjectProperty.homMk (ModuleCat.ofHom Q.subtype)
  let g : J.obj Z ⟶ J.obj X := ObjectProperty.homMk (ModuleCat.ofHom (e'.toLinearMap.comp Q.mkQ))
  let S := ShortComplex.mk f g (by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    ext x
    change e' (Q.mkQ x.val) = 0
    have hq : Q.mkQ x.val = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr x.property
    rw [hq,map_zero])
  have hS : S.ShortExact := by
    apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful (categoryOInclusion K L H (nPos H Δ))
    apply ModuleCat.shortComplex_shortExact
    · intro x
      change e' (Q.mkQ x) = 0 ↔ ∃ y : Q, y.val = x
      constructor
      · intro hx
        exact ⟨⟨x,(Submodule.Quotient.mk_eq_zero Q).mp (e'.injective (hx.trans (map_zero _).symm))⟩,rfl⟩
      · rintro ⟨y,rfl⟩
        have hq : Q.mkQ y.val = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr y.property
        rw [hq,map_zero]
    · exact Q.subtype_injective
    · exact e'.surjective.comp Q.mkQ_surjective
  have hz (n : ℕ) : Subsingleton (Ext (J.obj Z) (J.obj Y) n) :=
    ext_subsingleton_of_forward_isZero H Δ lam mu hl hm (T.obj X) v hv n
  have hHom (a : J.obj Z ⟶ J.obj Y) : a = 0 := by
    letI := hz 0
    exact (Ext.mk₀_bijective _ _).1 (Subsingleton.elim (Ext.mk₀ a) (Ext.mk₀ 0))
  let raw : (B ⟶ J.obj Y) ≃ₗ[K] (Q →ₗ[U] Y.obj) :=
    (InducedCategory.homLinearEquiv (R := K)).trans (ModuleCat.homLinearEquiv (S := K))
  exact ⟨(homKernelExt1Equiv (R := K) hS (J.obj Y) hHom (hz 1)).symm.trans raw⟩

end BGG.TranslationWallExt
