import BGG.CategoryO.TranslationUpperClosure

/-! Each integral translation fiber has exactly one surviving simple label. -/
noncomputable section
namespace BGG.Weight.RationalWeylWallLength
open BGG.RootWords BGG.Weight.RationalWeylDistance BGG.Weight.RationalWeylStabilizer

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
  [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic] (B : P.Base)

/-- Two labels in a fiber that have all wall descents are equal. -/
theorem eq_of_both_wall_descents (x : M) (hx : Closed P B x) (r s : P.weylGroup)
    (hr : ∀ i : B.support, P.coroot' i x = 0 → ¬ B.IsPos (P.weylGroupToPerm r i))
    (hs : ∀ i : B.support, P.coroot' i x = 0 → ¬ B.IsPos (P.weylGroupToPerm s i))
    (he : r • x = s • x) : r = s := by
  let u := r⁻¹*s
  have hu : u • x = x := by
    change (r⁻¹*s) • x = x
    rw [mul_smul,← he,inv_smul_smul]
  obtain ⟨a,ha,hmin⟩ := exists_minimal_word P B u
  have hfix : word P B a • x = x := by simpa only [ha] using hu
  have hmin' : ∀ b : List B.support, word P B b = word P B a → a.length ≤ b.length := by
    intro b hb
    exact hmin b (hb.trans ha)
  have hwall := minimal_word_uses_zero_walls P B x hx a hmin' hfix
  have hlen := length_mul_wall_word P B x hx r hr a hwall hmin'
  have hrus : r*u = s := by dsimp [u]; group
  rw [ha,hrus] at hlen
  have hle := ((length_maximal_iff_wall_descents P B x hx s).mpr hs) r he
  have hzero : a.length = 0 := by omega
  rw [List.length_eq_zero_iff.mp hzero,word_nil] at ha
  rw [← ha,mul_one] at hrus
  exact hrus

end BGG.Weight.RationalWeylWallLength

namespace BGG.TranslationWallFiber
open LieAlgebra.IsKilling Weight CategoryTheory.Limits
open Verma.FiniteSimpleRationalNorm TranslationIntegralFacet TranslationFunctors
open TranslationIntegralEquivalence RationalRootBaseTransport
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 3200000

/-- Each target weight in the Weyl orbit receives precisely one nonzero
translated simple from its fiber in a regular dominant integral block. -/
theorem existsUnique_surviving_label (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (w : (rootSystem H).weylGroup)
    (hf : RationalWeylDistance.InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd)) (shifted H Δ mu hm)) :
    ∃! v : (rootSystem H).weylGroup,
      Center.dotAction H Δ v.val mu = Center.dotAction H Δ w.val mu ∧
      ¬ IsZero ((translation H Δ lam mu
        (Center.integralWeight_sub H Δ hm (Center.integralWeight_of_dominantIntegral H Δ hd))).obj
        (orbitSimple H Δ lam v)) := by
  classical
  letI := Center.rootAutomorphism_finite (rootSystem H)
  letI : Fintype (rootSystem H).weylGroup := Fintype.ofFinite _
  let F := Finset.univ.filter
    (fun t : (rootSystem H).weylGroup => Center.dotAction H Δ t.val mu = Center.dotAction H Δ w.val mu)
  have hF : F.Nonempty := ⟨w,by simp [F]⟩
  obtain ⟨v,hv,hlen⟩ := Finset.exists_max_image F (weylLength H Δ) hF
  have hdot := (Finset.mem_filter.mp hv).2
  have hmax : ∀ t : (rootSystem H).weylGroup, WeylBruhatLE H Δ v t →
      Center.dotAction H Δ t.val mu = Center.dotAction H Δ v.val mu → t = v := by
    intro t hb he
    have hle := hlen t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans hdot⟩)
    rcases weylBruhatLE_eq_or_length_lt H Δ hb with h | h
    · exact h.symm
    · exact (not_lt_of_ge hle h).elim
  have hnon := (TranslationWallSurvival.nonzero_iff_bruhat_maximal H Δ _ lam mu hd hm hf v).mpr hmax
  refine ⟨v,⟨hdot,hnon⟩,?_⟩
  intro t ht
  let P := rationalPairing H
  let B := base (rootSystem H) Δ
  let x := shifted H Δ mu hm
  let y := shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd)
  obtain ⟨r,hr,hrp⟩ := TranslationWallDescents.exists_rational_lift H Δ t
  obtain ⟨s,hs,hsp⟩ := TranslationWallDescents.exists_rational_lift H Δ v
  have hdesc (z : (rootSystem H).weylGroup) (q : P.weylGroup)
      (hq : ∀ i : H.root, P.weylGroupToPerm q i = (rootSystem H).weylGroupToPerm z i)
      (hz : ∀ i : Δ.support, P.coroot' i x = 0 → ¬ Δ.IsPos ((rootSystem H).weylGroupToPerm z i)) :
      ∀ i : B.support, P.coroot' i x = 0 → ¬ B.IsPos (P.weylGroupToPerm q i) := by
    intro i hi
    rw [RationalRootBaseTransport.isPos_iff,hq]
    exact hz i hi
  have hrd := hdesc t r hrp ((TranslationWallDescents.nonzero_iff_wall_descents H Δ lam mu hd hm t hf).mp ht.2)
  have hsd := hdesc v s hsp ((TranslationWallDescents.nonzero_iff_wall_descents H Δ lam mu hd hm v hf).mp hnon)
  have he : r • x = s • x := by
    apply Subtype.ext
    rw [hr,hs]
    change t.val.weightEquiv (mu+Center.rho H Δ) = v.val.weightEquiv (mu+Center.rho H Δ)
    simpa only [Center.dotAction,sub_add_cancel] using
      congrArg (fun z => z + Center.rho H Δ) (ht.1.trans hdot.symm)
  have hsame := RationalWeylWallLength.eq_of_both_wall_descents P B x hf.2.1 r s hrd hsd he
  apply dominant_weylDot_injective H Δ hd
  have hact := congrArg (fun q : P.weylGroup => (q • y).val) hsame
  rw [hr,hs] at hact
  change t.val.weightEquiv (lam+Center.rho H Δ) - Center.rho H Δ =
    v.val.weightEquiv (lam+Center.rho H Δ) - Center.rho H Δ
  exact congrArg (fun z => z-Center.rho H Δ) hact

end BGG.TranslationWallFiber
