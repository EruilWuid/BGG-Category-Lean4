import BGG.CategoryO.TranslationSingleWall

/-! Reverse translation has no quotient at a simple label killed by forward translation. -/
noncomputable section
namespace BGG.TranslationWallVermaHead
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO TranslationFunctors TranslationIntegralEquivalence TranslationReverseVerma
open Weight Weight.RationalWeylDistance Weight.RationalRootBaseTransport
open Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
set_option maxHeartbeats 2200000

/-- The ambient module map from a reverse translate to a killed simple is zero by adjunction. -/
theorem hom_eq_zero_of_isZero_forward (lam mu : H →ₗ[K] K)
    (hl : Center.IntegralWeight H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (A : CentralCategory H Δ (Center.centralCharacter H Δ mu)) (v : W)
    (hv : IsZero ((translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)).obj
      (orbitSimple H Δ lam v))) :
    let R := translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)
    ∀ f : (R.obj A).obj →ₗ[U] (orbitSimple H Δ lam v).obj, f = 0 := by
  let h := Center.integralWeight_sub H Δ hm hl
  let hr := Center.integralWeight_sub H Δ hl hm
  let R := translation H Δ mu lam hr
  let X := orbitSimple H Δ lam v
  let adj := TranslationAdjunction.adjunction H Δ mu lam hr h
  let e := linearAdjointHom (K := K) adj A X
  change ∀ f : (R.obj A).obj →ₗ[U] X.obj, f = 0
  intro f
  let a : R.obj A ⟶ X := ObjectProperty.homMk (ModuleCat.ofHom f)
  have he : e a = e 0 := hv.eq_of_tgt _ _
  exact congrArg (fun m => m.hom.hom) (e.injective he)

/-- In a single-wall pair, the label paired with a surviving label is killed. -/
theorem paired_forward_isZero (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (i : Δ.support)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hi : (rationalPairing H).coroot' i (TranslationIntegralFacet.shifted H Δ mu hm) = 0)
    (hu : ∀ j : Δ.support, (rationalPairing H).coroot' j (TranslationIntegralFacet.shifted H Δ mu hm) = 0 → j = i)
    (w : W)
    (hw : weylLength H Δ (w * weylSimple H Δ i) < weylLength H Δ w) :
    IsZero ((translation H Δ lam mu (Center.integralWeight_sub H Δ hm
      (Center.integralWeight_of_dominantIntegral H Δ hd))).obj
      (orbitSimple H Δ lam (w * weylSimple H Δ i))) := by
  let s := weylSimple H Δ i
  by_contra hn
  have hh := (TranslationSingleWall.nonzero_iff_length_decreases H Δ lam mu hd hm i hf hi hu (w*s)).mp hn
  change weylLength H Δ ((w*s)*s) < weylLength H Δ (w*s) at hh
  rw [mul_assoc, show s*s = 1 from weylSimple_mul_self H Δ i, mul_one] at hh
  exact (lt_asymm hw hh)

/-- In the single-wall pair, every map from a reverse translate to the Verma at the
killed label lands in its radical. In particular that Verma cannot be a quotient. -/
theorem range_le_radical_at_paired_label (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (i : Δ.support)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hi : (rationalPairing H).coroot' i (TranslationIntegralFacet.shifted H Δ mu hm) = 0)
    (hu : ∀ j : Δ.support, (rationalPairing H).coroot' j (TranslationIntegralFacet.shifted H Δ mu hm) = 0 → j = i)
    (A : CentralCategory H Δ (Center.centralCharacter H Δ mu)) (w : W)
    (hw : weylLength H Δ (w * weylSimple H Δ i) < weylLength H Δ w) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let R := translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)
    let ν := Center.dotAction H Δ (w * weylSimple H Δ i).val lam
    ∀ f : (R.obj A).obj →ₗ[U] Verma.Space H Δ ν, f.range ≤ Verma.maximalSubmodule H Δ ν := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let s := weylSimple H Δ i
  let v := w*s
  let ν := Center.dotAction H Δ v.val lam
  let R := translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)
  have hv := paired_forward_isZero H Δ lam mu hd hm i hf hi hu w hw
  change ∀ f : (R.obj A).obj →ₗ[U] Verma.Space H Δ ν, f.range ≤ Verma.maximalSubmodule H Δ ν
  intro f
  let Q := Verma.maximalSubmodule H Δ ν
  have hzero : Q.mkQ.comp f = 0 :=
    hom_eq_zero_of_isZero_forward H Δ lam mu hl hm A v hv _
  rintro _ ⟨x,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero Q).mp (DFunLike.congr_fun hzero x)

end BGG.TranslationWallVermaHead
