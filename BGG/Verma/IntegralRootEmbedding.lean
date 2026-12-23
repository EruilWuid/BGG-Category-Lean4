import BGG.Verma.IntegralReflection
import BGG.CategoryO.BlockLinkage
import BGG.Center.FiniteSimpleTrace
import BGG.Weight.WeylLength

/-! General positive-root embeddings for integral highest weights. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- A positive root is a nonnegative integral combination of actual simple roots. -/
theorem positive_root_combination (a : H.root) (ha : Δ.IsPos a) :
    ∃ c : Δ.support →₀ ℕ, (rootSystem H).root a =
      positiveCombination (k := K) (fun i : Δ.support => (rootSystem H).root i) c := by
  apply ha.induction_on_add
  · intro j hj
    exact ⟨Finsupp.single ⟨j,hj⟩ 1, by simp⟩
  · intro j k l hsum hj hk
    obtain ⟨c,hc⟩ := hj
    refine ⟨c + Finsupp.single ⟨k,hk⟩ 1, ?_⟩
    rw [map_add, positiveCombination_single, Nat.cast_one, one_smul, ← hc, hsum]

/-- Natural multiples of positive roots give the expected root-order inequality. -/
theorem weightLE_of_sub_eq_nat_root (a : H.root) (ha : Δ.IsPos a)
    (n : ℕ) {μ lam : H →ₗ[K] K} (h : lam-μ = (n : K) • (rootSystem H).root a) :
    WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) μ lam := by
  obtain ⟨c,hc⟩ := positive_root_combination H Δ a ha
  refine ⟨n • c, ?_⟩
  rw [map_nsmul, ← hc, ← Nat.cast_smul_eq_nsmul K, h]

/-- The dot action subtracts the shifted coroot value times the reflected root. -/
theorem rootDotWeight_eq (a : H.root) (lam : H →ₗ[K] K) :
    Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a) lam =
      lam - (lam + Center.rho H Δ) ((rootSystem H).coroot a) • (rootSystem H).root a := by
  simp only [Center.dotAction, RootPairing.Equiv.reflection_weightEquiv,
    RootPairing.reflection_apply, RootPairing.coroot', LinearMap.flip_apply,
    rootSystem_toLinearMap_apply]
  abel

/-- Non-dominant shifted integral weights have a strict simple-reflection ascent. -/
theorem exists_simpleDot_ascent (μ : H →ₗ[K] K) (hμ : Center.IntegralWeight H Δ μ)
    (hdom : ¬ DominantIntegral H Δ (μ + Center.rho H Δ)) :
    ∃ (i : Δ.support) (z : ℤ), μ ((generatorBasis H Δ).h' i) = (z : K) ∧ z ≤ -2 ∧
      WeightLE (k := K) (fun j : Δ.support => (rootSystem H).root j)
        μ (Center.simpleDotWeight H Δ i μ) ∧ μ ≠ Center.simpleDotWeight H Δ i μ := by
  classical
  have hi : ∃ i : Δ.support, ¬ ∃ n : ℕ,
      (μ + Center.rho H Δ) ((generatorBasis H Δ).h' i) = (n : K) := by
    simpa only [DominantIntegral, not_forall] using hdom
  obtain ⟨i,hi⟩ := hi
  obtain ⟨z,hz⟩ := hμ i
  have hneg : z ≤ -2 := by
    by_contra! hn
    apply hi
    refine ⟨(z+1).toNat, ?_⟩
    simp only [LinearMap.add_apply, Center.rho_coroot, hz]
    have hc : (((z+1).toNat : ℕ) : K) = ((z+1 : ℤ) : K) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z+1)
    rw [hc, Int.cast_add, Int.cast_one]
  have hc : (((-z-1).toNat : ℕ) : K) = -(z : K)-1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub, Int.cast_neg, Int.cast_one]
  refine ⟨i,z,hz,hneg,?_,?_⟩
  · refine ⟨Finsupp.single i (-z-1).toNat, ?_⟩
    rw [positiveCombination_single, hc, Center.simpleDotWeight, hz, ← generatorBasis_baseSupp H Δ i]
    module
  · intro he
    have hz0 : ((z : K)+1) • (generatorBasis H Δ).baseSupp i = 0 := by
      have hh : μ - ((z : K)+1) • (generatorBasis H Δ).baseSupp i = μ := by
        simpa only [Center.simpleDotWeight, hz] using he.symm
      exact sub_eq_self.mp hh
    have hroot : (generatorBasis H Δ).baseSupp i ≠ 0 := by
      rw [generatorBasis_baseSupp]
      exact (rootSystem H).ne_zero i
    have hscalar : (z : K)+1 = 0 := (smul_eq_zero.mp hz0).resolve_right hroot
    have hez : z+1 = 0 := by exact_mod_cast hscalar
    omega

/-- Every root reflection belongs to the actual simple-reflection group. -/
def rootReflectionGroup (a : H.root) : Center.simpleReflectionGroup H Δ :=
  ⟨RootPairing.Equiv.reflection (rootSystem H) a, by
    rw [Center.simpleReflectionGroup_eq_weylGroup]
    exact (rootSystem H).reflection_mem_weylGroup a⟩

/-- Arbitrary root dot reflections are involutive. -/
theorem rootDotWeight_involutive (a : H.root) (μ : H →ₗ[K] K) :
    Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a)
      (Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a) μ) = μ := by
  rw [← Center.dotAction_mul]
  have hs : RootPairing.Equiv.reflection (rootSystem H) a *
      RootPairing.Equiv.reflection (rootSystem H) a = 1 := by
    have hh := inv_mul_cancel (RootPairing.Equiv.reflection (rootSystem H) a)
    simpa only [RootPairing.Equiv.reflection_inv] using hh
  rw [hs, Center.dotAction_one]

/-- Simultaneous simple dot reflection transports the root relating a pair. -/
theorem simpleDot_rootDot (i : Δ.support) (a : H.root) (lam : H →ₗ[K] K) :
    Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H)
      ((rootSystem H).reflectionPerm i a)) (Center.simpleDotWeight H Δ i lam) =
      Center.simpleDotWeight H Δ i
        (Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a) lam) := by
  rw [Center.rootAutomorphism_reflection_conjugate, Center.dotAction_mul,
    Center.dotAction_mul, Center.dotAction_simpleReflection,
    Center.dotAction_simpleReflection, simpleDotWeight_involutive]

/-- The affine shift cancels in differences, and the positive-root coefficient is unchanged. -/
theorem simpleDot_sub_of_sub_eq_nat_root (i : Δ.support) (a : H.root) (n : ℕ)
    {μ lam : H →ₗ[K] K} (h : lam-μ = (n : K) • (rootSystem H).root a) :
    Center.simpleDotWeight H Δ i lam - Center.simpleDotWeight H Δ i μ =
      (n : K) • (rootSystem H).root ((rootSystem H).reflectionPerm i a) := by
  have he : Center.simpleDotWeight H Δ i lam - Center.simpleDotWeight H Δ i μ =
      (rootSystem H).reflection i (lam-μ) := by
    ext h
    rw [RootPairing.reflection_apply]
    simp only [Center.simpleDotWeight, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, RootPairing.coroot', LinearMap.flip_apply, rootSystem_toLinearMap_apply]
    rw [← generatorBasis_baseSupp H Δ i]
    have hc : (rootSystem H).coroot i = (generatorBasis H Δ).h' i :=
      (Subtype.ext (generatorBasis_h H Δ i)).symm
    rw [hc]
    ring
  rw [he,h,map_smul,RootPairing.root_reflectionPerm]

/-- Finite upward induction in a fixed actual dot orbit proves the integral root-pair case. -/
theorem embeds_integral_root_pair (μ : H →ₗ[K] K) (hμ : Center.IntegralWeight H Δ μ)
    (lam : H →ₗ[K] K) (hlam : Center.IntegralWeight H Δ lam)
    (a : H.root) (ha : Δ.IsPos a) (n : ℕ)
    (hrel : μ = Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a) lam)
    (hdiff : lam-μ = (n : K) • (rootSystem H).root a) : Embeds H Δ μ lam := by
  let := rootWeightOrder Δ
  let S : Set (H →ₗ[K] K) := Set.range (fun w : Center.simpleReflectionGroup H Δ =>
    Center.dotAction H Δ w μ)
  have hw : S.WellFoundedOn (fun ν η => η < ν) := (Center.dotOrbit_finite H Δ μ).wellFoundedOn
  have hall : ∀ ν ∈ S, ∀ lam : H →ₗ[K] K, Center.IntegralWeight H Δ lam →
      ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ,
      ν = Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a) lam →
      lam-ν = (n : K) • (rootSystem H).root a → Embeds H Δ ν lam := by
    intro ν hν
    apply hw.induction hν
    intro ν hν ih lam hlam a ha n hrel hdiff
    by_cases hn : n = 0
    · have he : lam = ν := sub_eq_zero.mp (by simpa [hn] using hdiff)
      rw [he]
      exact Embeds.refl H Δ ν
    have hνint : Center.IntegralWeight H Δ ν := by
      obtain ⟨w,rfl⟩ := hν
      exact CategoryO.integralWeight_dotAction H Δ w μ hμ
    by_cases hd : DominantIntegral H Δ (ν + Center.rho H Δ)
    · have hle : ν ≤ lam := weightLE_of_sub_eq_nat_root H Δ a ha n hdiff
      have hback : lam = Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a) ν := by
        rw [hrel,rootDotWeight_involutive]
      have hb := Center.dominantIntegral_weylBounded H Δ _ hd (rootReflectionGroup H Δ a)
      have he : rootReflectionGroup H Δ a • (ν + Center.rho H Δ) = lam + Center.rho H Δ := by
        rw [hback]
        simp only [rootReflectionGroup, Center.dotAction, sub_add_cancel]
        rfl
      obtain ⟨c,hc⟩ := hb
      have hrev : lam ≤ ν := by
        refine ⟨c, ?_⟩
        rw [he, add_sub_add_right_eq_sub] at hc
        exact hc
      have heq : ν = lam := le_antisymm hle hrev
      rw [heq]
      exact Embeds.refl H Δ lam
    · obtain ⟨i,z,hz,hzneg,hle,hne⟩ := exists_simpleDot_ascent H Δ ν hνint hd
      by_cases hai : a = i.val
      · subst a
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        have hscalar : lam ((generatorBasis H Δ).h' i)+1 = ((m+1 : ℕ) : K) := by
          apply smul_left_injective K ((rootSystem H).ne_zero i)
          rw [hrel,Center.dotAction_simpleReflection,Center.simpleDotWeight,
            generatorBasis_baseSupp] at hdiff
          simpa only [sub_sub_cancel] using hdiff
        have hlam' : lam ((generatorBasis H Δ).h' i) = (m : K) := by
          push_cast at hscalar
          exact add_right_cancel hscalar
        rw [hrel,Center.dotAction_simpleReflection]
        exact embeds_simpleDot_of_nat H Δ lam i m hlam'
      · let ν' := Center.simpleDotWeight H Δ i ν
        let lam' := Center.simpleDotWeight H Δ i lam
        let a' := (rootSystem H).reflectionPerm i a
        have hν' : ν' ∈ S := by
          obtain ⟨w,hw⟩ := hν
          change Center.dotAction H Δ w μ = ν at hw
          refine ⟨Center.simpleWeyl H Δ i * w, ?_⟩
          change Center.dotAction H Δ
            (RootPairing.Equiv.reflection (rootSystem H) i * w.val) μ = ν'
          rw [Center.dotAction_mul,hw,Center.dotAction_simpleReflection]
        have hlam' : Center.IntegralWeight H Δ lam' := by
          have ht := CategoryO.integralWeight_dotAction H Δ (Center.simpleWeyl H Δ i) lam hlam
          simpa only [Center.simpleWeyl,Center.dotAction_simpleReflection] using ht
        have ha' : Δ.IsPos a' := (Weight.simpleReflection_isPos_iff H Δ ha i).mpr hai
        have hrel' : ν' = Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a') lam' := by
          dsimp [ν',lam',a']
          rw [simpleDot_rootDot,← hrel]
        have hdiff' : lam'-ν' = (n : K) • (rootSystem H).root a' :=
          simpleDot_sub_of_sub_eq_nat_root H Δ i a n hdiff
        have hrec := ih ν' hν' (lt_of_le_of_ne hle hne) lam' hlam' a' ha' n hrel' hdiff'
        obtain ⟨zz,hzz⟩ := hlam' i
        have hνvalue : ν' ((generatorBasis H Δ).h' i) = (((-z-1).toNat : ℕ) : K)-1 := by
          let : IsAddTorsionFree L := .of_isTorsionFree K L
          have hc : (((-z-1).toNat : ℕ) : K) = -(z : K)-1 := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega),
              Int.cast_sub,Int.cast_neg,Int.cast_one]
          dsimp [ν']
          rw [Center.simpleDotWeight_apply_coroot,hz,LieAlgebra.Basis.A_diag_eq_two,
            Int.cast_ofNat,hc]
          ring
        have ht := embeds_simpleDot_transfer H Δ lam' ν' i zz hzz (-z-1).toNat hνvalue hrec
        simpa only [ν',lam',simpleDotWeight_involutive] using ht
  exact hall μ ⟨1,Center.dotAction_one H Δ μ⟩ lam hlam a ha n hrel hdiff

/-- Humphreys 4.6, integral highest weights: every nonnegative integral positive-root wall embeds. -/
theorem embeds_positive_root_of_integral (lam : H →ₗ[K] K)
    (hlam : Center.IntegralWeight H Δ lam) (a : H.root) (ha : Δ.IsPos a)
    (n : ℕ) (hn : (lam + Center.rho H Δ) ((rootSystem H).coroot a) = (n : K)) :
    Embeds H Δ (lam - (n : K) • (rootSystem H).root a) lam := by
  let μ := Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a) lam
  have he : μ = lam - (n : K) • (rootSystem H).root a := by
    dsimp [μ]
    rw [rootDotWeight_eq,hn]
    rfl
  have hμ : Center.IntegralWeight H Δ μ :=
    CategoryO.integralWeight_dotAction H Δ (rootReflectionGroup H Δ a) lam hlam
  rw [← he]
  apply embeds_integral_root_pair H Δ μ hμ lam hlam a ha n rfl
  rw [he,sub_sub_cancel]

/-- Integrality on simple coroots implies integrality on every actual coroot. -/
theorem integralWeight_coroot (lam : H →ₗ[K] K) (hlam : Center.IntegralWeight H Δ lam)
    (a : H.root) : ∃ z : ℤ, lam ((rootSystem H).coroot a) = (z : K) := by
  have ha := Δ.coroot_mem_span_int a
  generalize (rootSystem H).coroot a = h at ha ⊢
  induction ha using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨i,hi,rfl⟩ := hh
    have hc : (rootSystem H).coroot i = (generatorBasis H Δ).h' ⟨i,hi⟩ :=
      (Subtype.ext (generatorBasis_h H Δ ⟨i,hi⟩)).symm
    rw [hc]
    exact hlam ⟨i,hi⟩
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨z,hz⟩ := ihx
    obtain ⟨w,hw⟩ := ihy
    exact ⟨z+w,by rw [map_add,hz,hw,Int.cast_add]⟩
  | smul r x hx ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨r*z,by rw [map_zsmul,hz,← Int.cast_smul_eq_zsmul K,smul_eq_mul,Int.cast_mul]⟩

/-- The root-order hypothesis forces a shifted integral reflection coefficient to be nonnegative. -/
theorem nat_shifted_coroot_of_reflection_le (lam : H →ₗ[K] K)
    (hlam : Center.IntegralWeight H Δ lam) (a : H.root) (ha : Δ.IsPos a)
    (hle : WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i)
      (Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a) lam) lam) :
    ∃ n : ℕ, (lam + Center.rho H Δ) ((rootSystem H).coroot a) = (n : K) := by
  have hshift : Center.IntegralWeight H Δ (lam + Center.rho H Δ) := by
    intro i
    obtain ⟨z,hz⟩ := hlam i
    exact ⟨z+1, by simp only [LinearMap.add_apply, Center.rho_coroot,hz,Int.cast_add,Int.cast_one]⟩
  obtain ⟨z,hz⟩ := integralWeight_coroot H Δ _ hshift a
  have hznonneg : 0 ≤ z := by
    by_contra! hzneg
    have hc : (((-z).toNat : ℕ) : K) = -(z : K) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg]
    have hrev : WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) lam
        (Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a) lam) := by
      apply weightLE_of_sub_eq_nat_root H Δ a ha (-z).toNat
      rw [rootDotWeight_eq,hz,hc]
      module
    have he := weightLE_antisymm Δ.linearIndepOn_root hle hrev
    rw [rootDotWeight_eq,hz] at he
    have hs : (z : K) • (rootSystem H).root a = 0 := sub_eq_self.mp he
    have hz0 : (z : K) = 0 := (smul_eq_zero.mp hs).resolve_right ((rootSystem H).ne_zero a)
    have hzint : z = 0 := by exact_mod_cast hz0
    omega
  refine ⟨z.toNat, ?_⟩
  rw [hz,← Int.toNat_of_nonneg hznonneg]
  norm_cast

/-- Humphreys 4.6 in root-order form, for integral highest weights and arbitrary positive roots. -/
theorem embeds_positive_root_of_weightLE (lam : H →ₗ[K] K)
    (hlam : Center.IntegralWeight H Δ lam) (a : H.root) (ha : Δ.IsPos a)
    (hle : WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i)
      (Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a) lam) lam) :
    Embeds H Δ (Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a) lam) lam := by
  obtain ⟨n,hn⟩ := nat_shifted_coroot_of_reflection_le H Δ lam hlam a ha hle
  rw [rootDotWeight_eq,hn]
  exact embeds_positive_root_of_integral H Δ lam hlam a ha n hn

end BGG.Verma






