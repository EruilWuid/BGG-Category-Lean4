import BGG.CategoryO.TranslationWallFiber
import BGG.CategoryO.TranslationReverseCharacter

/-! A single integral wall has a two-element Weyl fiber. -/
noncomputable section
namespace BGG.Weight.RationalWeylStabilizer
open BGG.RootWords BGG.Weight.RationalWeylDistance

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
  [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic] (B : P.Base)

theorem eq_one_or_simple_of_single_wall (x : M) (hx : Closed P B x) (i : B.support)
    (hi : ∀ j : B.support, P.coroot' j x = 0 → j = i)
    (g : P.weylGroup) (hg : g • x = x) : g = 1 ∨ g = simple P B i := by
  obtain ⟨a,rfl,hmin⟩ := exists_minimal_word P B g
  have hw := minimal_word_uses_zero_walls P B x hx a hmin hg
  have ha : ∀ j ∈ a, j = i := fun j hj => hi j (hw j hj)
  clear hw hmin hg
  induction a with
  | nil => exact Or.inl (word_nil P B)
  | cons j a ih =>
    have hi' := ha j List.mem_cons_self
    subst j
    rcases ih (fun k hk => ha k (List.mem_cons_of_mem _ hk)) with he | he
    · exact Or.inr (by rw [word_cons,he,mul_one])
    · exact Or.inl (by rw [word_cons,he,simple_mul_self])

end BGG.Weight.RationalWeylStabilizer

namespace BGG.TranslationSingleWall
open LieAlgebra.IsKilling Weight CategoryTheory CategoryTheory.Limits BGG.CategoryO
open Verma.FiniteSimpleRationalNorm TranslationIntegralFacet TranslationFunctors
open TranslationIntegralEquivalence RationalRootBaseTransport TranslationVermaFiltration
open scoped ModuleCat.Algebra
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 3200000

/-- The integral dot-weight fiber at a single wall contains exactly the original
label and its product with the wall reflection on the right. -/
theorem fiber_iff (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (i : Δ.support)
    (hclosed : RationalWeylDistance.Closed (rationalPairing H) (base (rootSystem H) Δ) (shifted H Δ mu hm))
    (hi : (rationalPairing H).coroot' i (shifted H Δ mu hm) = 0)
    (huniq : ∀ j : Δ.support, (rationalPairing H).coroot' j (shifted H Δ mu hm) = 0 → j = i)
    (w v : (rootSystem H).weylGroup) :
    Center.dotAction H Δ v.val mu = Center.dotAction H Δ w.val mu ↔
      v = w ∨ v = w * weylSimple H Δ i := by
  let P := rationalPairing H
  let B := base (rootSystem H) Δ
  let x := shifted H Δ mu hm
  let y := shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd)
  let s := weylSimple H Δ i
  constructor
  · intro he
    obtain ⟨r,hr,_⟩ := TranslationWallDescents.exists_rational_lift H Δ w
    obtain ⟨q,hq,_⟩ := TranslationWallDescents.exists_rational_lift H Δ v
    have hxy : q • x = r • x := by
      apply Subtype.ext
      rw [hq,hr]
      change v.val.weightEquiv (mu+Center.rho H Δ) = w.val.weightEquiv (mu+Center.rho H Δ)
      simpa only [Center.dotAction,sub_add_cancel] using congrArg (fun z => z+Center.rho H Δ) he
    have hfix : (r⁻¹*q) • x = x := by rw [mul_smul,hxy,inv_smul_smul]
    have hz := RationalWeylStabilizer.eq_one_or_simple_of_single_wall P B x hclosed i huniq
      (r⁻¹*q) hfix
    have hre : r*(r⁻¹*q) = q := by group
    rcases hz with h | h
    · left
      have he' : q=r := by rw [h,mul_one] at hre; exact hre.symm
      have hact : v • y.val = w • y.val := by rw [← hq y,he',hr]
      apply dominant_weylDot_injective H Δ hd
      exact congrArg (fun z => z-Center.rho H Δ) hact
    · right
      have he' : q=r*RootWords.simple P B i := by rw [h] at hre; exact hre.symm
      have hs : (RootWords.simple P B i • y).val = s • y.val := coe_reflection H i y
      have hact : v • y.val = (w*s) • y.val := by
        rw [← hq y,he',mul_smul,hr,hs,← mul_smul]
      apply dominant_weylDot_injective H Δ hd
      exact congrArg (fun z => z-Center.rho H Δ) hact
  · rintro (rfl|rfl)
    · rfl
    · have hc := cast_coroot H x i
      rw [show P.coroot' i x = 0 from hi,map_zero] at hc
      have hfix : s • (mu+Center.rho H Δ) = mu+Center.rho H Δ := by
        change (rootSystem H).reflection i (mu+Center.rho H Δ) = _
        have hz : (rootSystem H).coroot' i (mu+Center.rho H Δ) = 0 := hc.symm
        rw [RootPairing.reflection_apply,hz,zero_smul,sub_zero]
      change (w*s) • (mu+Center.rho H Δ) - Center.rho H Δ =
        w • (mu+Center.rho H Δ) - Center.rho H Δ
      rw [mul_smul,hfix]

/-- At a single wall the surviving labels are exactly those with a right descent
at the wall reflection. -/
theorem nonzero_iff_length_decreases (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (i : Δ.support)
    (hf : RationalWeylDistance.InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd)) (shifted H Δ mu hm))
    (hi : (rationalPairing H).coroot' i (shifted H Δ mu hm) = 0)
    (huniq : ∀ j : Δ.support, (rationalPairing H).coroot' j (shifted H Δ mu hm) = 0 → j = i)
    (w : (rootSystem H).weylGroup) :
    ¬ IsZero ((translation H Δ lam mu
      (Center.integralWeight_sub H Δ hm (Center.integralWeight_of_dominantIntegral H Δ hd))).obj
      (orbitSimple H Δ lam w)) ↔ weylLength H Δ (w * weylSimple H Δ i) < weylLength H Δ w := by
  rw [TranslationWallDescents.nonzero_iff_wall_descents H Δ lam mu hd hm w hf]
  constructor
  · intro h
    exact weylLength_mul_simple_lt_of_not_isPos H Δ w i (h i hi)
  · intro h j hj
    have he := huniq j hj
    subst j
    intro hp
    have hlen := weylLength_mul_simple_of_isPos H Δ w i hp
    omega

/-- The actual wall-crossing endofunctor, formed by translation to the wall and back. -/
def wallCrossing (lam mu : H →ₗ[K] K)
    (hl : Center.IntegralWeight H Δ lam) (hm : Center.IntegralWeight H Δ mu) :
    CentralCategory H Δ (Center.centralCharacter H Δ lam) ⥤
      CentralCategory H Δ (Center.centralCharacter H Δ lam) :=
  translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl) ⋙
    translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)

/-- The character of a single-wall crossing on a Verma is the sum of the two
actual Verma characters at the labels paired by the wall reflection. -/
theorem wallCrossing_verma_character (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (i : Δ.support)
    (hf : RationalWeylDistance.InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd)) (shifted H Δ mu hm))
    (hi : (rationalPairing H).coroot' i (shifted H Δ mu hm) = 0)
    (huniq : ∀ j : Δ.support, (rationalPairing H).coroot' j (shifted H Δ mu hm) = 0 → j = i)
    (w : (rootSystem H).weylGroup) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let V := blockVerma H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ w.val lam)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
    BGG.formalCharacter H ((wallCrossing H Δ lam mu hl hm).obj V).obj =
      Verma.formalCharacter H Δ (Center.dotAction H Δ w.val lam) +
        Verma.formalCharacter H Δ (Center.dotAction H Δ (w * weylSimple H Δ i).val lam) := by
  classical
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let V := blockVerma H Δ χ (Center.dotAction H Δ w.val lam)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
  let W := blockVerma H Δ ψ (Center.dotAction H Δ w.val mu)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
  let T := translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)
  let T' := translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)
  obtain ⟨e⟩ := TranslationIntegralFacet.translated_verma H Δ _ lam mu hl hm hf w
  let e' : T.obj V ≅ W := e
  let e'' := (centralCategoryInclusion H Δ χ).mapIso (T'.mapIso e')
  have hC := BGG.formalCharacter_eq_of_equiv (H := H) e''.toLinearEquiv
  letI := Center.rootAutomorphism_finite (rootSystem H)
  let fiber := {v : (rootSystem H).weylGroup // Center.dotAction H Δ w.val mu = Center.dotAction H Δ v.val mu}
  letI := Fintype.ofFinite fiber
  let s := weylSimple H Δ i
  let a : fiber := ⟨w,rfl⟩
  let b : fiber := ⟨w*s,((fiber_iff H Δ lam mu hd hm i hf.2.1 hi huniq w (w*s)).mpr (Or.inr rfl)).symm⟩
  have hne : a ≠ b := by
    intro h
    have hv : w = w*s := congrArg Subtype.val h
    have he : 1=s := mul_left_cancel (by simpa only [mul_one] using hv)
    exact weylSimple_ne_one H Δ i he.symm
  have hu : (Finset.univ : Finset fiber) = {a,b} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (fiber_iff H Δ lam mu hd hm i hf.2.1 hi huniq w v.val).mp v.property.symm with ht | ht
    · exact Or.inl (Subtype.ext ht)
    · exact Or.inr (Subtype.ext ht)
  have hSum := TranslationReverseCharacter.character_eq_sum H Δ _ lam mu hd hm hf w
  change BGG.formalCharacter H (T'.obj W).obj =
    ∑ v : fiber, Verma.formalCharacter H Δ (Center.dotAction H Δ v.val.val lam) at hSum
  rw [hu,Finset.sum_pair hne] at hSum
  exact hC.trans hSum

end BGG.TranslationSingleWall
