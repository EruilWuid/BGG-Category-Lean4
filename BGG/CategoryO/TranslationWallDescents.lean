import BGG.CategoryO.TranslationWallSurvival
import BGG.Weight.RationalWeylWallLength
import BGG.Weight.RationalRootBaseTransport
import BGG.Weight.WeylLongestComplement

/-! The integral wall criterion in terms of actual simple right descents. -/
noncomputable section
namespace BGG.TranslationWallDescents
open LieAlgebra.IsKilling Weight CategoryTheory CategoryTheory.Limits
open Verma.FiniteSimpleRationalNorm TranslationIntegralFacet TranslationFunctors
open TranslationIntegralEquivalence RationalRootBaseTransport
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 2400000

/-- Lift the actual Weyl element to the rational restricted group with the same root permutation. -/
theorem exists_rational_lift (Δ : (rootSystem H).Base) (w : (rootSystem H).weylGroup) :
    ∃ v : (rationalPairing H).weylGroup,
      (∀ x : (rootSystem H).rootSpan ℚ, (v • x).val = w • x.val) ∧
      (∀ i : H.root, (rationalPairing H).weylGroupToPerm v i = (rootSystem H).weylGroupToPerm w i) := by
  let g : Center.simpleReflectionGroup H Δ :=
    ⟨w.val, by rw [Center.simpleReflectionGroup_eq_weylGroup H Δ]; exact w.property⟩
  obtain ⟨v,hv⟩ := rational_weyl_lift H Δ g
  have h (x : (rootSystem H).rootSpan ℚ) : (v • x).val = w • x.val := hv x
  refine ⟨v,h,?_⟩
  intro i
  apply (rootSystem H).root.injective
  have hi := h ((rationalPairing H).root i)
  change (v • (rationalPairing H).root i).val = w • (rootSystem H).root i at hi
  rw [RootPairing.weylGroup_apply_root,RootPairing.weylGroup_apply_root] at hi
  exact hi

theorem length_eq_of_rational_lift (w : (rootSystem H).weylGroup) (v : (rationalPairing H).weylGroup)
    (h : ∀ i : H.root, (rationalPairing H).weylGroupToPerm v i = (rootSystem H).weylGroupToPerm w i) :
    RootWords.length (rationalPairing H) (base (rootSystem H) Δ) v = weylLength H Δ w := by
  rw [weylLength_eq_rootWords_length, RootWords.length_eq_card_inversions, RootWords.length_eq_card_inversions]
  apply congrArg Finset.card
  ext a
  simp only [RootWords.mem_inversions, RationalRootBaseTransport.isPos_iff, h]

/-- A label is maximal in the target Bruhat fiber exactly when each simple
zero wall at the dominant representative is a right descent. -/
theorem maximal_iff_wall_descents (mu : H →ₗ[K] K)
    (hm : Center.IntegralWeight H Δ mu) (w : (rootSystem H).weylGroup)
    (hclosed : RationalWeylDistance.Closed (rationalPairing H) (base (rootSystem H) Δ)
      (shifted H Δ mu hm)) :
    (∀ v : (rootSystem H).weylGroup, WeylBruhatLE H Δ w v →
      Center.dotAction H Δ v.val mu = Center.dotAction H Δ w.val mu → v = w) ↔
      ∀ i : Δ.support, (rationalPairing H).coroot' i (shifted H Δ mu hm) = 0 →
        ¬ Δ.IsPos ((rootSystem H).weylGroupToPerm w i) := by
  let x := shifted H Δ mu hm
  constructor
  · intro h i hi hp
    let s := weylSimple H Δ i
    have hcast := cast_coroot H x i
    rw [show (rationalPairing H).coroot' i x = 0 from hi, map_zero] at hcast
    have hfix : s • (mu + Center.rho H Δ) = mu + Center.rho H Δ := by
      change (rootSystem H).reflection i (mu + Center.rho H Δ) = _
      have hz : (rootSystem H).coroot' i (mu + Center.rho H Δ) = 0 := hcast.symm
      rw [RootPairing.reflection_apply,hz,zero_smul,sub_zero]
    have he : Center.dotAction H Δ (w*s).val mu = Center.dotAction H Δ w.val mu := by
      change (w*s) • (mu+Center.rho H Δ) - Center.rho H Δ =
        w • (mu+Center.rho H Δ) - Center.rho H Δ
      rw [mul_smul,hfix]
    have hlen := weylLength_mul_simple_of_isPos H Δ w i hp
    have hlt : weylLength H Δ w < weylLength H Δ (w*s) := by
      change weylLength H Δ (w*s) = _ at hlen
      omega
    have hb : WeylBruhatLE H Δ w (w*s) :=
      .single ⟨i,Δ.isPos_of_mem_support i.property,rfl,hlt⟩
    have hsame := h _ hb he
    rw [hsame] at hlt
    exact (lt_irrefl _ hlt)
  · intro h v hv he
    obtain ⟨r,hr,hrp⟩ := exists_rational_lift H Δ w
    obtain ⟨s,hs,hsp⟩ := exists_rational_lift H Δ v
    have hneg : ∀ i : (base (rootSystem H) Δ).support,
        (rationalPairing H).coroot' i x = 0 →
        ¬ (base (rootSystem H) Δ).IsPos ((rationalPairing H).weylGroupToPerm r i) := by
      intro i hi
      rw [RationalRootBaseTransport.isPos_iff, hrp]
      exact h i hi
    have hsame : s • x = r • x := by
      apply Subtype.ext
      rw [hs,hr]
      change v.val.weightEquiv (mu + Center.rho H Δ) = w.val.weightEquiv (mu + Center.rho H Δ)
      have hh := congrArg (fun z => z + Center.rho H Δ) he
      simpa only [Center.dotAction, sub_add_cancel] using hh
    have hle := ((RationalWeylWallLength.length_maximal_iff_wall_descents
      (rationalPairing H) (base (rootSystem H) Δ) x hclosed r).mpr hneg) s hsame
    rw [length_eq_of_rational_lift H Δ v s hsp, length_eq_of_rational_lift H Δ w r hrp] at hle
    rcases weylBruhatLE_eq_or_length_lt H Δ hv with h | h
    · exact h.symm
    · exact (not_lt_of_ge hle h).elim

/-- The integral translation survives precisely at the labels having all the simple wall descents. -/
theorem nonzero_iff_wall_descents (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (w : (rootSystem H).weylGroup)
    (hf : RationalWeylDistance.InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd)) (shifted H Δ mu hm)) :
    ¬ IsZero ((translation H Δ lam mu
      (Center.integralWeight_sub H Δ hm (Center.integralWeight_of_dominantIntegral H Δ hd))).obj
      (orbitSimple H Δ lam w)) ↔
      ∀ i : Δ.support, (rationalPairing H).coroot' i (shifted H Δ mu hm) = 0 →
        ¬ Δ.IsPos ((rootSystem H).weylGroupToPerm w i) :=
  (TranslationWallSurvival.nonzero_iff_bruhat_maximal H Δ _ lam mu hd hm hf w).trans
    (maximal_iff_wall_descents H Δ mu hm w hf.2.1)

end BGG.TranslationWallDescents
