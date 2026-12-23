import BGG.CategoryO.VermaExtDominantCohomology
import BGG.CategoryO.ExtSourceCompositionSupport
import BGG.CategoryO.TranslationWallPairedMultiplicity
import BGG.Weight.WeylLongestComplement

/-! The longest-label starting case for the exact projective dimensions of regular simples. -/

noncomputable section

namespace BGG.RegularSimpleDimensionBase

open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.Verma BGG.Weight Module StandardFiltrationCriterion
open scoped ModuleCat.Algebra Classical
attribute [local instance] VermaHigherExtBounds.linkage_noetherian VermaHigherExtBounds.linkage_hasExt

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "w₀" => RootWords.longest (rootSystem H) Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

/-- Every element strictly below the longest length has a right simple ascent. -/
theorem exists_right_ascent (w : W) (h : weylLength H Δ w < weylLength H Δ w₀) :
    ∃ i : Δ.support, weylLength H Δ (w * weylSimple H Δ i) = weylLength H Δ w + 1 := by
  obtain ⟨i,hi⟩ := exists_simple_left_ascent H Δ w⁻¹ (by simpa only [weylLength_inv] using h)
  refine ⟨i,?_⟩
  have he : (w * weylSimple H Δ i)⁻¹ = weylSimple H Δ i * w⁻¹ := by
    rw [mul_inv_rev, weylSimple_inv]
  rw [← weylLength_inv H Δ (w * weylSimple H Δ i), he]
  simpa only [weylLength_inv] using hi

/-- The unique element of maximal length is the longest element. -/
theorem eq_longest_of_length_eq (w : W) (h : weylLength H Δ w = weylLength H Δ w₀) : w = w₀ := by
  have hzero : weylLength H Δ (w*w₀) = 0 := by
    rw [weylLength_mul_longest, h, Nat.sub_self]
  have he := (weylLength_eq_zero_iff H Δ _).mp hzero
  have hv : w = (w₀)⁻¹ := by
    calc
      w = (w*w₀)*(w₀)⁻¹ := by simp [mul_assoc]
      _ = (w₀)⁻¹ := by rw [he,one_mul]
  simpa only [RootWords.longest_inv] using hv

/-- The genuine Verma at the longest label is simple via the strict bound on radical factors. -/
def longestVermaIso (lam : H →ₗ[K] K) (hl : DominantIntegral H Δ lam) :
    NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ (w₀).val lam) ≅
      NativeVermaExtensions.simpleObj H Δ (Center.dotAction H Δ (w₀).val lam) := by
  let μ := Center.dotAction H Δ (w₀).val lam
  let N := Verma.maximalSubmodule H Δ μ
  let hN := (Verma.isInCategoryO H Δ μ).submodule N
  have hz : Subsingleton N := by
    by_contra hn
    letI : Nontrivial N := not_subsingleton_iff_nontrivial.mp hn
    obtain ⟨ν,⟨p,hp⟩,_⟩ := exists_minimal_simple_head H Δ hN
    have he := TranslationWallPairedMultiplicity.multiplicity_le_of_surjective H Δ hN
      (Verma.simpleQuotient_isInCategoryO H Δ ν) p hp ν
    rw [characterMultiplicity_simple, Finsupp.single_eq_same] at he
    obtain ⟨v,_,hv⟩ := RegularProjectiveDimension.maximal_factor_longer H Δ lam hl w₀ ν (by omega)
    exact (not_lt_of_ge (RegularProjectiveDimension.length_le_longest H Δ v)) hv
  letI : Subsingleton N := hz
  have hbot : N = ⊥ := by
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : N) 0)
  let p := N.mkQ
  have hp : Function.Injective p := LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_mkQ, hbot])
  exact ObjectProperty.isoMk _ (LinearEquiv.ofBijective p ⟨hp,N.mkQ_surjective⟩).toModuleIso

/-- At the longest label, the top Ext group into the dominant simple is nonzero. -/
theorem longest_nonzero (lam : H →ₗ[K] K) (hl : DominantIntegral H Δ lam) :
    ¬ Subsingleton (Ext (NativeVermaExtensions.simpleObj H Δ (Center.dotAction H Δ (w₀).val lam))
      (NativeVermaExtensions.simpleObj H Δ lam) (weylLength H Δ w₀)) := by
  intro h
  letI := ExtSourceCompositionSupport.source_subsingleton_of_iso (longestVermaIso H Δ lam hl)
    (NativeVermaExtensions.simpleObj H Δ lam) (weylLength H Δ w₀) h
  have he := VermaExtDominantCohomology.finrank_ext H Δ lam hl w₀ (weylLength H Δ w₀)
  have hzero : finrank K (VermaExtDominantCohomology.vermaExt H Δ lam w₀ (weylLength H Δ w₀)) = 0 :=
    finrank_zero_of_subsingleton
  rw [hzero] at he
  simp at he

end BGG.RegularSimpleDimensionBase
