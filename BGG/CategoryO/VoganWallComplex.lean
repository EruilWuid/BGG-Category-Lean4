import BGG.CategoryO.TranslationWallRoundTrip
import BGG.CategoryO.TranslationWallHeadSocle
import BGG.CategoryO.Idempotents

/-! The actual three-term complex appearing in the wall-crossing form of Vogan's conjecture. -/
noncomputable section
namespace BGG.VoganWallComplex

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO TranslationFunctors TranslationIntegralEquivalence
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
set_option maxHeartbeats 2400000

/-- A split injection from a nonzero module into an indecomposable one is surjective. -/
private theorem surjective_of_split_injection {R M X : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup X] [Module R X] [Nontrivial X]
    (hM : ModuleIndecomposable R M) (f : X →ₗ[R] M) (r : M →ₗ[R] X)
    (hr : ∀ x, r (f x) = x) : Function.Surjective f := by
  let t := f.comp r
  have ht : IsIdempotentElem t := by
    show t * t = t
    ext x
    change f (r (f (r x))) = f (r x)
    rw [hr]
  rcases hM.idempotent_eq_zero_or_one t ht with h | h
  · obtain ⟨x,hx⟩ := exists_ne (0 : X)
    have hzero : f x = 0 := by
      have hfix : t (f x) = f x := by change f (r (f x)) = f x; rw [hr]
      simpa only [h,LinearMap.zero_apply] using hfix.symm
    exact (hx ((hr x).symm.trans (by rw [hzero,map_zero]))).elim
  · intro x
    exact ⟨r x,DFunLike.congr_fun h x⟩

/-- Humphreys 8.10: the end maps of the wall-crossed surviving simple have zero composite. -/
theorem exists_complex (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (j : Δ.support)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hj : (rationalPairing H).coroot' j (TranslationIntegralFacet.shifted H Δ mu hm) = 0)
    (hu : ∀ i : Δ.support, (rationalPairing H).coroot' i (TranslationIntegralFacet.shifted H Δ mu hm) = 0 → i = j)
    (w : W) (hw : weylLength H Δ (w * weylSimple H Δ j) < weylLength H Δ w) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let X := orbitSimple H Δ lam w
    let Z := (TranslationSingleWall.wallCrossing H Δ lam mu hl hm).obj X
    ∃ i : X.obj →ₗ[U] Z.obj, ∃ p : Z.obj →ₗ[U] X.obj,
      Function.Injective i ∧ Function.Surjective p ∧ p.comp i = 0 := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let χ := Center.centralCharacter H Δ lam
  let X := orbitSimple H Δ lam w
  let η := Center.dotAction H Δ w.val lam
  let T := translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)
  let R := translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)
  let Z := R.obj (T.obj X)
  let Y := R.obj (orbitSimple H Δ mu w)
  have hw' := (TranslationSingleWall.nonzero_iff_length_decreases H Δ lam mu hd hm j hf hj hu w).mpr hw
  obtain ⟨e⟩ := TranslationWallSurvival.survives_of_bruhat_maximal H Δ _ lam mu hd hm hf w
    ((TranslationWallSurvival.nonzero_iff_bruhat_maximal H Δ _ lam mu hd hm hf w).mp hw')
  let e' : Z ≅ Y := R.mapIso e
  have hZ : IsInCategoryO K L H (nPos H Δ) Z.obj := Z.property.1
  have hY : IsInCategoryO K L H (nPos H Δ) Y.obj := Y.property.1
  have hmul : characterMultiplicity H Δ hZ η = 2 := by
    have he := ProjectiveMultiplicity.characterMultiplicity_equiv H Δ hZ hY
      ((centralCategoryInclusion H Δ χ).mapIso e').toLinearEquiv
    exact (congrArg (fun c => c η) he).trans
      (TranslationWallRoundTrip.surviving_multiplicity_eq_two H Δ lam mu hd hm j hf hj hu w hw)
  have hind := (TranslationWallHeadSocle.head_and_socle H Δ lam mu hd hm hf w hw').2.2
  obtain ⟨⟨i,hi⟩,⟨p,hp⟩⟩ := TranslationSimpleWallCrossing.exists_mono_epi H Δ lam mu hd hm hf w hw'
  let f : X.obj →ₗ[U] Z.obj := i.hom.hom
  let g : Z.obj →ₗ[U] X.obj := p.hom.hom
  have hfi : Function.Injective f := (centralCategory_mono_iff_injective H Δ χ i).mp hi
  have hg : Function.Surjective g := (centralCategory_epi_iff_surjective H Δ χ p).mp hp
  refine ⟨f,g,hfi,hg,?_⟩
  by_contra hn
  letI : IsSimpleModule U X.obj := Verma.simpleQuotient_isSimple H Δ η
  letI : Nontrivial X.obj := IsSimpleModule.nontrivial U _
  let u := LinearEquiv.ofBijective (g.comp f)
    ⟨LinearMap.injective_of_ne_zero hn,LinearMap.surjective_of_ne_zero hn⟩
  let r := u.symm.toLinearMap.comp g
  have hret (x : X.obj) : r (f x) = x := u.symm_apply_apply x
  have hsurj := surjective_of_split_injection hind f r hret
  have heq := ProjectiveMultiplicity.characterMultiplicity_equiv H Δ
    (Verma.simpleQuotient_isInCategoryO H Δ η) hZ (LinearEquiv.ofBijective f ⟨hfi,hsurj⟩)
  have heq' := congrArg (fun c => c η) heq
  change characterMultiplicity H Δ (Verma.simpleQuotient_isInCategoryO H Δ η) η =
    characterMultiplicity H Δ hZ η at heq'
  rw [hmul,characterMultiplicity_simple,Finsupp.single_eq_same] at heq'
  omega

end BGG.VoganWallComplex
