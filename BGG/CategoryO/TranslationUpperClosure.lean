import BGG.CategoryO.TranslationWallDescents

/-! The upper-closure inequalities as a criterion for integral simple translation. -/
noncomputable section
namespace BGG.Weight.RationalWeylUpperClosure
open BGG.RootWords BGG.Weight.RationalWeylDistance BGG.Weight.RationalWeylWallSign

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
  [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic] (B : P.Base)

/-- A point obtained from the dominant chamber lies in the upper closure of
the transported chamber when no positive root that was strictly positive
on that chamber becomes a zero wall. -/
def upperWalls (x y : M) (w : P.weylGroup) : Prop :=
  ∀ a : ι, B.IsPos a → P.coroot' a (w • y) = 0 → P.coroot' a (w • x) ≤ 0

private theorem nonpositive_of_negative (x : M) (hx : Closed P B x) (a : ι)
    (ha : ¬ B.IsPos a) : P.coroot' a x ≤ 0 := by
  letI := P.indexNeg
  have hh := nonneg_on_positive P B hx ((RootPairing.Base.IsPos.neg_iff_not B a).mpr ha)
  change 0 ≤ P.toLinearMap x (P.coroot (P.reflectionPerm a a)) at hh
  rw [RootPairing.coroot_reflectionPerm, P.coreflection_apply_self,map_neg] at hh
  change 0 ≤ -(P.coroot' a x) at hh
  exact neg_nonneg.mp hh

theorem upperWalls_iff_descents (x y : M) (hx : ∀ i : B.support, 0 < P.coroot' i x)
    (hy : Closed P B y) (w : P.weylGroup) :
    upperWalls P B x y w ↔
      ∀ i : B.support, P.coroot' i y = 0 → ¬ B.IsPos (P.weylGroupToPerm w i) := by
  constructor
  · intro h i hi hp
    let a := P.weylGroupToPerm w i
    have he : P.weylGroupToPerm w⁻¹ a = (i : ι) := by simp [a,map_inv]
    have hz : P.coroot' a (w • y) = 0 := by rw [coroot_smul, he, hi]
    have hn := h a hp hz
    rw [coroot_smul, he] at hn
    exact not_lt_of_ge hn (hx i)
  · intro h a ha hz
    let b := P.weylGroupToPerm w⁻¹ a
    have he : P.weylGroupToPerm w b = a := by simp [b,map_inv]
    have hbz : P.coroot' b y = 0 := by simpa only [coroot_smul,b] using hz
    have hbn : ¬ B.IsPos b := by
      intro hb
      have hh := image_negative_of_root_zero P B y hy w h hb hbz
      rw [he] at hh
      exact hh ha
    rw [coroot_smul]
    exact nonpositive_of_negative P B x (fun i => (hx i).le) b hbn

end BGG.Weight.RationalWeylUpperClosure

namespace BGG.TranslationUpperClosure
open LieAlgebra.IsKilling BGG.Lie.RootTriangular CategoryTheory.Limits
open Verma.FiniteSimpleRationalNorm TranslationIntegralFacet TranslationFunctors
open TranslationIntegralEquivalence Weight.RationalRootBaseTransport
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 2400000

/-- Upper-closure conditions on the actual positive roots, using rational coroot values. -/
def upperWalls (lam mu : H →ₗ[K] K)
    (hl : Center.IntegralWeight H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (w : (rootSystem H).weylGroup) : Prop :=
  ∀ a : H.root, Δ.IsPos a →
    (rationalPairing H).coroot' ((rootSystem H).weylGroupToPerm w⁻¹ a) (shifted H Δ mu hm) = 0 →
    (rationalPairing H).coroot' ((rootSystem H).weylGroupToPerm w⁻¹ a) (shifted H Δ lam hl) ≤ 0

private theorem shifted_strict (lam : H →ₗ[K] K) (hd : DominantIntegral H Δ lam) (i : Δ.support) :
    0 < (rationalPairing H).coroot' i
      (shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd)) := by
  obtain ⟨n,hn⟩ := hd i
  have hc : (rootSystem H).coroot i = (generatorBasis H Δ).h' i :=
    (Subtype.ext (generatorBasis_h H Δ i)).symm
  have hr : (rationalPairing H).coroot' i
      (shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd)) = (n:ℚ)+1 := by
    apply FaithfulSMul.algebraMap_injective ℚ K
    rw [cast_coroot]
    change (lam+Center.rho H Δ) ((rootSystem H).coroot i) = _
    rw [LinearMap.add_apply, hc, Center.rho_coroot, hn]
    simp only [map_add,map_natCast,map_one]
  rw [hr]
  positivity

/-- For a dominant integral source, survival of translation is equivalent
to the upper-closure inequalities on all actual positive roots. -/
theorem nonzero_iff_upperWalls (lam mu : H →ₗ[K] K)
    (hd : DominantIntegral H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (w : (rootSystem H).weylGroup)
    (hf : Weight.RationalWeylDistance.InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd)) (shifted H Δ mu hm)) :
    ¬ IsZero ((translation H Δ lam mu
      (Center.integralWeight_sub H Δ hm (Center.integralWeight_of_dominantIntegral H Δ hd))).obj
      (orbitSimple H Δ lam w)) ↔
      upperWalls H Δ lam mu (Center.integralWeight_of_dominantIntegral H Δ hd) hm w := by
  let P := rationalPairing H
  let B := base (rootSystem H) Δ
  let x := shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd)
  let y := shifted H Δ mu hm
  obtain ⟨u,_,hp⟩ := TranslationWallDescents.exists_rational_lift H Δ w
  have hperm : P.weylGroupToPerm u = (rootSystem H).weylGroupToPerm w := Equiv.ext hp
  have hinv : ∀ a : H.root, P.weylGroupToPerm u⁻¹ a = (rootSystem H).weylGroupToPerm w⁻¹ a := by
    intro a
    rw [map_inv,map_inv,hperm]
  have hcondition : upperWalls H Δ lam mu (Center.integralWeight_of_dominantIntegral H Δ hd) hm w ↔
      Weight.RationalWeylUpperClosure.upperWalls P B x y u := by
    unfold upperWalls Weight.RationalWeylUpperClosure.upperWalls
    simp only [RootWords.coroot_smul, Weight.RationalRootBaseTransport.isPos_iff, hinv, B, x, y, P]
  have hdesc : (∀ i : Δ.support, P.coroot' i y = 0 → ¬ Δ.IsPos ((rootSystem H).weylGroupToPerm w i)) ↔
      (∀ i : B.support, P.coroot' i y = 0 → ¬ B.IsPos (P.weylGroupToPerm u i)) := by
    constructor
    · intro h i hi
      rw [Weight.RationalRootBaseTransport.isPos_iff, hp]
      exact h i hi
    · intro h i hi hpos
      apply h i hi
      rw [Weight.RationalRootBaseTransport.isPos_iff, hp]
      exact hpos
  exact (TranslationWallDescents.nonzero_iff_wall_descents H Δ lam mu hd hm w hf).trans
    (hdesc.trans ((Weight.RationalWeylUpperClosure.upperWalls_iff_descents P B x y
      (shifted_strict H Δ lam hd) hf.2.1 u).symm.trans hcondition.symm))

end BGG.TranslationUpperClosure
