import BGG.CategoryO.RegularSimpleDimensionBase
import BGG.CategoryO.WallCrossingSimpleSupport
import BGG.CategoryO.TranslationWallExt

/-! Exact projective dimensions of all actual simples on a dominant integral dot orbit. -/

noncomputable section

namespace BGG.RegularSimpleProjectiveDimension

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian LieAlgebra.IsKilling
open BGG.Verma BGG.Lie.RootTriangular BGG.CategoryO BGG.Weight
open TranslationFunctors TranslationIntegralEquivalence StandardFiltrationCriterion
open scoped Classical ModuleCat.Algebra
attribute [local instance] VermaHigherExtBounds.linkage_noetherian
  VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt
  Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "len" => weylLength H Δ
local notation "d" w => (2 * len w₀ - len w : ℕ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

/-- The top Ext degree of each regular simple is attained against the actual dominant simple. -/
theorem top_ext_nonzero (lam : H →ₗ[K] K) (hd : DominantIntegral H Δ lam) (w : W) :
    ¬ Subsingleton (Ext (NativeVermaExtensions.simpleObj H Δ (Center.dotAction H Δ w.val lam))
      (NativeVermaExtensions.simpleObj H Δ lam) (d w)) := by
  suffices h : ∀ k : ℕ, ∀ w : W, len w₀ - len w = k →
      ¬ Subsingleton (Ext (NativeVermaExtensions.simpleObj H Δ (Center.dotAction H Δ w.val lam))
        (NativeVermaExtensions.simpleObj H Δ lam) (d w)) by
    exact h _ w rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w hk
    have hwmax := RegularProjectiveDimension.length_le_longest H Δ w
    by_cases hw : len w = len w₀
    · have he := RegularSimpleDimensionBase.eq_longest_of_length_eq H Δ w hw
      subst w
      have hnum : (d w₀) = len w₀ := by omega
      rw [hnum]
      exact RegularSimpleDimensionBase.longest_nonzero H Δ lam hd
    have hlt : len w < len w₀ := by omega
    obtain ⟨i,hi⟩ := RegularSimpleDimensionBase.exists_right_ascent H Δ w hlt
    let s := weylSimple H Δ i
    let v := w*s
    have hvl : len v = len w + 1 := hi
    have hvmax := RegularProjectiveDimension.length_le_longest H Δ v
    have hvn := ih (len w₀-len v) (by omega) v rfl
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let mu := TranslationSimpleWallWeight.wallWeight H Δ lam i
    let hm := TranslationSimpleWallWeight.wall_integral H Δ lam hl i
    let χ := Center.centralCharacter H Δ lam
    let T := translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)
    let R := translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)
    let J := centralCategoryToO H Δ χ
    let Y := NativeVermaExtensions.simpleObj H Δ lam
    let X := orbitSimple H Δ lam v
    let Z := R.obj (T.obj X)
    obtain ⟨hf, hzero, hu⟩ := TranslationSimpleWallWeight.setup H Δ lam hd i
    have hvs : v*s = w := by dsimp only [v,s]; rw [mul_assoc,weylSimple_mul_self, mul_one]
    have hdesc : len (v*weylSimple H Δ i) < len v := by
      rw [show v*weylSimple H Δ i = w from hvs, hvl]
      exact Nat.lt_succ_self _
    have hsurv := (TranslationSingleWall.nonzero_iff_length_decreases H Δ lam mu hd hm i hf hzero hu v).mpr hdesc
    obtain ⟨⟨j,hj⟩,_⟩ := TranslationSimpleWallCrossing.exists_mono_epi H Δ lam mu hd hm hf v hsurv
    let f : X.obj →ₗ[U] Z.obj := j.hom.hom
    have hfi : Function.Injective f := (centralCategory_mono_iff_injective H Δ χ j).mp hj
    let Q := f.range
    let hZ := Z.property.1
    let e : J.obj X ≅ criterionObj H Δ (hZ.submodule Q) :=
      ObjectProperty.isoMk _ (LinearEquiv.ofInjective f hfi).toModuleIso
    have hA : ¬ Subsingleton (Ext (criterionObj H Δ (hZ.submodule Q)) Y (d v)) := fun h =>
      hvn (ExtSourceCompositionSupport.source_subsingleton_of_iso e Y (d v) h)
    have hone : IsZero (T.obj (orbitSimple H Δ lam (1 : W))) := by
      by_contra h
      have h' := (TranslationSingleWall.nonzero_iff_length_decreases H Δ lam mu hd hm i hf hzero hu 1).mp h
      rw [weylLength_one] at h'
      omega
    have hmid := TranslationWallExt.ext_subsingleton_of_forward_isZero H Δ lam mu hl hm
      (T.obj X) (1 : W) hone (d v)
    letI := hmid
    have hdot : Center.dotAction H Δ ((1 : W).val) lam = lam := by
      rw [show (1 : W).val = 1 from rfl, Center.dotAction_one]
    let e₁ : J.obj (orbitSimple H Δ lam (1 : W)) ≅ Y :=
      eqToIso (congrArg (NativeVermaExtensions.simpleObj H Δ) hdot)
    have hB : Subsingleton (Ext (criterionObj H Δ hZ) Y (d v)) :=
      StandardFiltration.target_ext_subsingleton_of_iso (J.obj Z) e₁ (d v)
    have hQ := ExtSourceCompositionSupport.ext_succ_not_subsingleton
      (submoduleSequence_shortExact H Δ hZ Q) Y (d v) hB hA
    have hdegree : (d v) + 1 = (d w) := by omega
    rw [hdegree] at hQ
    intro hW
    apply hQ
    apply ExtSourceCompositionSupport.ext_subsingleton_of_source_support H Δ Y (d w) (hZ.quotient Q)
    intro ν hν
    have hadd := congrArg (fun a => a ν) (characterMultiplicity_submodule_add_quotient H Δ hZ Q)
    simp only [Finsupp.add_apply] at hadd
    have hsub := characterMultiplicity_nonneg H Δ (hZ.submodule Q) ν
    have hpos : 0 < characterMultiplicity H Δ hZ ν := by omega
    obtain ⟨t,ht,he | he⟩ := WallCrossingSimpleSupport.support H Δ lam hd i w hi ν hpos
    · subst t
      rw [ht]
      exact hW
    · rw [ht]
      let L' := NativeVermaExtensions.simpleObj H Δ (Center.dotAction H Δ t.val lam)
      letI := (projectiveDimension_le_iff _ _).mp (RegularProjectiveDimension.simple_projectiveDimension_le H Δ lam hd t)
      have htmax := RegularProjectiveDimension.length_le_longest H Δ t
      letI : HasProjectiveDimensionLT L' (d w) :=
        hasProjectiveDimensionLT_of_ge _ ((d t) + 1) _ (by omega)
      exact HasProjectiveDimensionLT.subsingleton L' (d w) (d w) le_rfl Y

/-- Humphreys 6.9: the exact projective dimension of every regular integral simple. -/
theorem simple_projectiveDimension_eq (lam : H →ₗ[K] K) (hd : DominantIntegral H Δ lam) (w : W) :
    projectiveDimension (NativeVermaExtensions.simpleObj H Δ (Center.dotAction H Δ w.val lam)) = (d w : ℕ) := by
  apply le_antisymm (RegularProjectiveDimension.simple_projectiveDimension_le H Δ lam hd w)
  by_contra h
  let X := NativeVermaExtensions.simpleObj H Δ (Center.dotAction H Δ w.val lam)
  letI : HasProjectiveDimensionLT X (d w) := projectiveDimension_lt_iff.mp (lt_of_not_ge h)
  exact top_ext_nonzero H Δ lam hd w
    (HasProjectiveDimensionLT.subsingleton X (d w) (d w) le_rfl (NativeVermaExtensions.simpleObj H Δ lam))

end BGG.RegularSimpleProjectiveDimension
