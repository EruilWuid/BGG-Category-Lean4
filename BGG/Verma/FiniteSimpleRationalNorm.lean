import BGG.Weight.RationalWeylInvariantForm
import BGG.Weight.RationalRootRestriction
import BGG.Verma.ExtremalWeights
import BGG.Verma.RootPartitionIndex
import BGG.Center.DominantOrbit

/-! Actual finite-simple weights have bounded rational Weyl norm. -/
noncomputable section
namespace BGG.Verma.FiniteSimpleRationalNorm
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight.RationalWeylInvariantForm
open scoped Classical BigOperators
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local instance weightRat : Module ℚ (H →ₗ[K] K) := Module.compHom _ (algebraMap ℚ K)
local instance cartanRat : Module ℚ H := Module.compHom _ (algebraMap ℚ K)

abbrev rationalPairing := (rootSystem H).restrictScalars ℚ

/-- Integral simple-coroot values put the weight itself inside the rational span of the roots. -/
theorem integral_mem_rootSpan (μ : H →ₗ[K] K) (hμ : Center.IntegralWeight H Δ μ) :
    μ ∈ (rootSystem H).rootSpan ℚ := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ (show (1:K) ≠ 0 from one_ne_zero)
  let l := (f.comp (μ.restrictScalars ℚ)).comp ((rootSystem H).corootSpan ℚ).subtype
  letI : (rationalPairing H).toLinearMap.IsPerfPair := (rationalPairing H).isPerfPair_toLinearMap; let x := (rationalPairing H).toLinearMap.toPerfPair.symm l
  have he : (x.val : H →ₗ[K] K) = μ := by
    apply (Center.cartanBasis H Δ).ext
    intro i
    have hc : (rootSystem H).coroot i = (generatorBasis H Δ).h' i :=
      (Subtype.ext (generatorBasis_h H Δ i)).symm
    have hr := (rootSystem H).restrictScalars_toLinearMap_apply_apply ℚ x ((rootSystem H).corootSpanMem ℚ i)
    have hh : (rationalPairing H).toLinearMap x ((rootSystem H).corootSpanMem ℚ i) =
        f (μ ((rootSystem H).coroot i)) :=
      congrArg (fun g : Module.Dual ℚ ((rootSystem H).corootSpan ℚ) => g ((rootSystem H).corootSpanMem ℚ i))
        ((rationalPairing H).toLinearMap.toPerfPair.apply_symm_apply l)
    change algebraMap ℚ K ((rationalPairing H).toLinearMap x ((rootSystem H).corootSpanMem ℚ i)) =
      x.val ((rootSystem H).coroot i) at hr
    obtain ⟨z,hz⟩ := hμ i
    rw [Center.cartanBasis_apply,← hc,← hr,hh,hc,hz]
    have hfz : f (z : K) = (z : ℚ) := by
      simpa only [zsmul_one,hf] using (map_zsmul f z (1:K))
    rw [hfz]; simp
  exact he ▸ x.property

/-- The rational realization is the original weight with its proved membership. -/
def rationalWeight (μ : H →ₗ[K] K) (hμ : Center.IntegralWeight H Δ μ) : (rootSystem H).rootSpan ℚ :=
  ⟨μ,integral_mem_rootSpan H Δ μ hμ⟩

/-- Rational coroot evaluations agree with the original Cartan evaluations after scalar extension. -/
theorem cast_coroot (x : (rootSystem H).rootSpan ℚ) (a : H.root) :
    algebraMap ℚ K ((rationalPairing H).coroot' a x) = x.val ((rootSystem H).coroot a) :=
  (rootSystem H).restrictScalars_toLinearMap_apply_apply ℚ x ((rootSystem H).corootSpanMem ℚ a)

/-- Genuine rational root reflections agree with the ambient reflections on rational vectors. -/
theorem coe_reflection (i : H.root) (x : (rootSystem H).rootSpan ℚ) :
    ((rationalPairing H).reflection i x).val = (rootSystem H).reflection i x.val := by
  rw [RootPairing.reflection_apply,RootPairing.reflection_apply]
  let inc := ((rootSystem H).rootSpan ℚ).subtype; change inc (x - ((rationalPairing H).coroot' i x) • (rationalPairing H).root i) = _
  rw [map_sub inc x (((rationalPairing H).coroot' i x) • (rationalPairing H).root i),inc.map_smul ((rationalPairing H).coroot' i x) ((rationalPairing H).root i),algebra_compatible_smul K ((rationalPairing H).coroot' i x) (inc ((rationalPairing H).root i))]
  exact congrArg (fun c : K => x.val - c • (rootSystem H).root i) (cast_coroot H x i)

/-- Every ambient simple-reflection word acts through an actual Weyl element of the rational restriction. -/
theorem rational_weyl_lift (g : Center.simpleReflectionGroup H Δ) :
    ∃ u : (rationalPairing H).weylGroup, ∀ x : (rootSystem H).rootSpan ℚ, (u • x).val = g • x.val := by
  rcases g with ⟨g,hg⟩
  change ∃ u : (rationalPairing H).weylGroup, ∀ x : (rootSystem H).rootSpan ℚ, (u • x).val = g • x.val
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    exact ⟨RootPairing.weylGroup.ofIdx (rationalPairing H) i,coe_reflection H i⟩
  | one => exact ⟨1,fun x => by simp⟩
  | mul a b _ _ ia ib =>
    obtain ⟨u,hu⟩ := ia; obtain ⟨v,hv⟩ := ib
    exact ⟨u*v,fun x => by rw [mul_smul,mul_smul,hu,hv]⟩
  | inv a _ ia =>
    obtain ⟨u,hu⟩ := ia
    refine ⟨u⁻¹,fun x => ?_⟩
    have hh := congrArg (fun z : H →ₗ[K] K => a⁻¹ • z) (hu (u⁻¹ • x))
    simpa only [smul_inv_smul,inv_smul_smul] using hh.symm

/-- Positive pairing against each original simple root at a dominant integral weight, weak form. -/
theorem pairing_nonneg_simple (B : (rationalPairing H).Base) (lam : H →ₗ[K] K)
    (hd : DominantIntegral H Δ lam) (i : Δ.support) :
    0 ≤ form (rationalPairing H) B (rationalWeight H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      ((rationalPairing H).root i) := by
  let x := rationalWeight H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd)
  obtain ⟨m,hm⟩ := hd i
  have hc : (rootSystem H).coroot i = (generatorBasis H Δ).h' i := (Subtype.ext (generatorBasis_h H Δ i)).symm
  have hq : (rationalPairing H).coroot' i x = (m:ℚ) := by
    apply FaithfulSMul.algebraMap_injective ℚ K
    rw [cast_coroot,hc]
    change lam ((generatorBasis H Δ).h' i) = _; simpa only [map_natCast] using hm
  change 0 ≤ form (rationalPairing H) B x ((rationalPairing H).root i)
  rw [form_root,hq]
  exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m))
    (form_pos (rationalPairing H) B ((rationalPairing H).ne_zero i)).le

/-- Root order bounds squared norm between two dominant integral ambient weights. -/
theorem norm_mono_dominant (B : (rationalPairing H).Base) (a b : H →ₗ[K] K)
    (ha : DominantIntegral H Δ a) (hb : DominantIntegral H Δ b)
    (hab : WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) a b) :
    let x := rationalWeight H Δ a (Center.integralWeight_of_dominantIntegral H Δ ha)
    let y := rationalWeight H Δ b (Center.integralWeight_of_dominantIntegral H Δ hb)
    form (rationalPairing H) B x x ≤ form (rationalPairing H) B y y := by
  intro x y
  let A := form (rationalPairing H) B
  obtain ⟨c,hc⟩ := hab
  have he : y-x = ∑ i : Δ.support, c i • (rationalPairing H).root i := by
    apply Subtype.ext
    change b-a = _
    rw [hc,positiveCombination_eq_finite_sum]
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Nat.cast_smul_eq_nsmul] <;>
    rfl
  have hpair : 0 ≤ A (x+y) (y-x) := by
    rw [he,map_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [map_nsmul,LinearMap.map_add₂]
    exact nsmul_nonneg (add_nonneg (pairing_nonneg_simple H Δ B a ha i)
      (pairing_nonneg_simple H Δ B b hb i)) _
  have hs : A y x = A x y := (invariantForm (rationalPairing H) B).symm.eq y x
  rw [LinearMap.map_add₂,map_sub (A x) y x,map_sub (A y) y x,hs] at hpair
  change A x x ≤ A y y
  linarith

attribute [local instance] simpleLieRingModule simpleLieModule

/-- Every actual weight of the dominant finite simple obeys the Weyl-invariant norm bound
in the genuine rational root span. -/
theorem simple_weight_norm_le [IsAlgClosed K] (B : (rationalPairing H).Base)
    (lam ν : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hν : weightCharacter (M:=SimpleQuotient H Δ lam) ν ≠ 0) :
    ∃ hi : Center.IntegralWeight H Δ ν,
      let x := rationalWeight H Δ ν hi
      let y := rationalWeight H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd)
      form (rationalPairing H) B x x ≤ form (rationalPairing H) B y y := by
  letI := simpleQuotient_finite_of_dominantIntegral H Δ lam hd
  have low (χ : H →ₗ[K] K) (hc : weightCharacter (M:=SimpleQuotient H Δ lam) χ ≠ 0) :
      WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) χ lam := by
    by_contra hn
    exact hc (simple_character_eq_zero_of_not_le H Δ lam χ hn)
  have hi := Center.integralWeight_of_weightLE H Δ (Center.integralWeight_of_dominantIntegral H Δ hd) (low ν hν)
  refine ⟨hi,?_⟩
  let x := rationalWeight H Δ ν hi
  obtain ⟨g,hg⟩ := Center.exists_dominantIntegral_in_weyl_orbit H Δ hi
  let w : (rootSystem H).weylGroup := ⟨g.val,Center.simpleReflectionGroup_le_weylGroup H Δ g.property⟩
  have hn : weightCharacter (M:=SimpleQuotient H Δ lam) (g • ν) ≠ 0 := by
    change weightCharacter (M:=SimpleQuotient H Δ lam) (w • ν) ≠ 0
    rwa [WeightReflection.weightCharacter_weyl]
  obtain ⟨u,hu⟩ := rational_weyl_lift H Δ g
  have he : u • x = rationalWeight H Δ (g • ν) (Center.integralWeight_of_dominantIntegral H Δ hg) :=
    Subtype.ext (hu x)
  have h := norm_mono_dominant H Δ B (g • ν) lam hg hd (low _ hn)
  change form (rationalPairing H) B x x ≤ _
  rw [← form_invariant (rationalPairing H) B u x x,he]
  exact h
end BGG.Verma.FiniteSimpleRationalNorm
