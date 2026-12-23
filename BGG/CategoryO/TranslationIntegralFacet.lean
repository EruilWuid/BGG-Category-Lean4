import BGG.Weight.RationalWeylDistance
import BGG.Verma.FiniteSimpleRationalNorm
import BGG.CategoryO.TranslationVermaFiltration
import BGG.Center.DominantShift

noncomputable section
namespace BGG.TranslationIntegralFacet
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.TranslationFunctors
open BGG.TranslationVermaFiltration BGG.Verma BGG.Verma.FiniteSimpleRationalNorm
open BGG.Weight.RationalWeylDistance BGG.Weight.RationalWeylInvariantForm
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] simpleLieRingModule simpleLieModule
attribute [local instance] FiniteSimpleRationalNorm.weightRat FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
set_option maxHeartbeats 1600000

/-- The actual shifted integral weight in the rational root span. -/
def shifted (lam : H →ₗ[K] K) (h : Center.IntegralWeight H Δ lam) : (rootSystem H).rootSpan ℚ :=
  rationalWeight H Δ lam h + rationalWeight H Δ (Center.rho H Δ)
    (Center.integralWeight_of_dominantIntegral H Δ (Center.rho_dominantIntegral H Δ))

/-- The restricted enveloping character of a finite simple computes its ordinary character. -/
theorem factorCharacter_simple (a ν : H →ₗ[K] K) (ha : DominantIntegral H Δ a) :
    factorCharacter H Δ (SimpleQuotient H Δ a) ν = weightCharacter (M:=SimpleQuotient H Δ a) ν := by
  let E := SimpleQuotient H Δ a
  letI := simpleQuotient_finite_of_dominantIntegral H Δ a ha
  obtain ⟨b,χ,hb⟩ := (FiniteRepresentation.weightSemisimple (M:=E) H).exists_fin_weightBasis
  have hN := weightCharacter_eq_card_basis b χ hb ν
  letI := TensorIdentity.restrictedModule (E:=E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedTower (E:=E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedComm (E:=E) (bPos H Δ).incl
  letI := lieRingModuleOfEnveloping (k:=K) (g:=bPos H Δ) (M:=E)
  letI := lieModuleOfEnveloping (k:=K) (g:=bPos H Δ) (M:=E)
  letI := LieRingModule.compLieHom E (BorelFlag.cartanInclusion H Δ)
  letI := LieModule.compLieHom E (BorelFlag.cartanInclusion H Δ)
  refine (weightCharacter_eq_card_basis b χ ?_ ν).trans hN.symm
  intro i h
  change PBW.envelopingMap (bPos H Δ).incl (UniversalEnvelopingAlgebra.ι K
    (BorelFlag.cartanInclusion H Δ h)) • b i = _
  rw [PBW.envelopingMap_iota]
  exact hb i h

/-- In the integral rational-face case an occurring finite-simple displacement linked to
the proposed target equals the prescribed translation displacement. -/
theorem key (B : (rationalPairing H).Base) (lam mu θ : H →ₗ[K] K)
    (hl : Center.IntegralWeight H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) B (shifted H Δ lam hl) (shifted H Δ mu hm))
    (hθ : weightCharacter (M:=SimpleQuotient H Δ
      (representative H Δ lam mu (Center.integralWeight_sub H Δ hm hl))) θ ≠ 0)
    (g : (rootSystem H).weylGroup) (hg : lam + θ = Center.dotAction H Δ g.val mu) :
    θ = mu-lam := by
  let h := Center.integralWeight_sub H Δ hm hl
  let η := representative H Δ lam mu h
  have hd := representative_dominant H Δ lam mu h
  let x := shifted H Δ lam hl
  let y := shifted H Δ mu hm
  obtain ⟨ht,hbound⟩ := simple_weight_norm_le H Δ B η θ hd hθ
  let z := rationalWeight H Δ θ ht
  let a := (Center.exists_dominantIntegral_in_weyl_orbit H Δ h).choose
  obtain ⟨v,hv⟩ := rational_weyl_lift H Δ a
  have hyx : (y-x).val = mu-lam := by
    change (mu + Center.rho H Δ) - (lam + Center.rho H Δ) = _
    abel
  have hv' : v • (y-x) = rationalWeight H Δ η (Center.integralWeight_of_dominantIntegral H Δ hd) := by
    apply Subtype.ext
    rw [hv,hyx] <;> rfl
  let g' : Center.simpleReflectionGroup H Δ := ⟨g.val, by rw [Center.simpleReflectionGroup_eq_weylGroup]; exact g.property⟩
  obtain ⟨w,hw⟩ := rational_weyl_lift H Δ g'
  have he : x+z = w • y := by
    apply Subtype.ext
    rw [hw]
    change (lam + Center.rho H Δ) + θ = g • (mu + Center.rho H Δ)
    change lam + θ = g • (mu + Center.rho H Δ) - Center.rho H Δ at hg
    rw [← sub_add_cancel (g • (mu + Center.rho H Δ)) (Center.rho H Δ),← hg]
    abel
  have hp : form (rationalPairing H) B z z ≤ form (rationalPairing H) B (y-x) (y-x) := by
    rw [← form_invariant (rationalPairing H) B v (y-x) (y-x),hv']
    exact hbound
  obtain ⟨hle,heq⟩ := orbit_distance (rationalPairing H) B x y hf w
  have hs : w • y-x = z := by rw [← he]; abel
  have hle' : distanceSq (rationalPairing H) B x (w • y) ≤ distanceSq (rationalPairing H) B x y := by
    unfold distanceSq
    rwa [hs]
  have hfix := heq.mp (le_antisymm hle' hle)
  rw [hfix] at he
  have hz : z = y-x := by rw [← he]; abel
  exact (congrArg Subtype.val hz).trans hyx

/-- All simultaneous Weyl translates of integral source and target retain a single Verma. -/
theorem translated_verma (B : (rationalPairing H).Base) (lam mu : H →ₗ[K] K)
    (hl : Center.IntegralWeight H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) B (shifted H Δ lam hl) (shifted H Δ mu hm))
    (w : (rootSystem H).weylGroup) :
    Nonempty ((translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)).obj
      (blockVerma H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ w.val lam)
        (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))) ≅
      blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ w.val mu)
        (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))) := by
  let h := Center.integralWeight_sub H Δ hm hl
  let η := representative H Δ lam mu h
  have hd := representative_dominant H Δ lam mu h
  letI := simpleQuotient_finite_of_dominantIntegral H Δ η hd
  let a := (Center.exists_dominantIntegral_in_weyl_orbit H Δ h).choose
  let a' : (rootSystem H).weylGroup := ⟨a.val,Center.simpleReflectionGroup_le_weylGroup H Δ a.property⟩
  have hdif : Center.dotAction H Δ w.val mu - Center.dotAction H Δ w.val lam = w • (mu-lam) := by
    change (w • (mu+Center.rho H Δ)-Center.rho H Δ) - (w • (lam+Center.rho H Δ)-Center.rho H Δ) = _
    rw [smul_sub,smul_add,smul_add]; abel
  apply iso_of_single_retained H Δ (SimpleQuotient H Δ η) _ _ _ _ (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam)) (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
  · rw [factorCharacter_simple H Δ η _ hd,hdif]
    have he : (w*a'⁻¹) • η = w • (mu-lam) := by
      change (w*a'⁻¹) • (a' • (mu-lam)) = _
      rw [mul_smul,inv_smul_smul]
    rw [← he]
    exact simple_character_extremal H Δ η hd _
  · intro ξ hξ hne
    rw [factorCharacter_simple H Δ η _ hd]
    by_contra hn
    obtain ⟨g,hg⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ ξ mu).mp hξ
    let t := w⁻¹ • (ξ-Center.dotAction H Δ w.val lam)
    have ht : weightCharacter (M:=SimpleQuotient H Δ η) t ≠ 0 := by
      change weightCharacter (M:=SimpleQuotient H Δ η) (w⁻¹ • _) ≠ 0
      rwa [WeightReflection.weightCharacter_weyl]
    have he : lam + t = Center.dotAction H Δ (w⁻¹*g).val mu := by
      dsimp only [t]
      rw [← hg]
      change lam + w⁻¹ • ((g • (mu+Center.rho H Δ)-Center.rho H Δ) -
        (w • (lam+Center.rho H Δ)-Center.rho H Δ)) = (w⁻¹*g) • (mu+Center.rho H Δ)-Center.rho H Δ
      simp only [smul_sub,inv_smul_smul,mul_smul]; abel
    have hk := key H Δ B lam mu t hl hm hf ht (w⁻¹*g) he
    have hc := congrArg (fun z : H →ₗ[K] K => w • z) hk
    change w • (w⁻¹ • (ξ-Center.dotAction H Δ w.val lam)) = w • (mu-lam) at hc
    rw [smul_inv_smul,← hdif] at hc
    exact hne (sub_left_inj.mp hc)
end BGG.TranslationIntegralFacet
