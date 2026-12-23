import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Tactic.NoncommRing

/-! Actual exponential reflection operators and their effect on weight multiplicities. -/
noncomputable section
namespace BGG.WeightReflection
attribute [local instance 100] LieRing.ofAssociativeRing

section Algebra
variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A] [Module ℚ A]

lemma exp_mulLeft_apply {a : A} (ha : IsNilpotent a) (b : A) :
    IsNilpotent.exp (LinearMap.mulLeft K a) b = IsNilpotent.exp a * b := by
  obtain ⟨n, hn⟩ := ha
  have hl : LinearMap.mulLeft K a ^ n = 0 := by simp [LinearMap.pow_mulLeft, hn]
  rw [IsNilpotent.exp_eq_sum hl, IsNilpotent.exp_eq_sum hn]
  simp [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.pow_mulLeft,
    Finset.sum_mul, smul_mul_assoc]

lemma exp_mulRight_apply {a : A} (ha : IsNilpotent a) (b : A) :
    IsNilpotent.exp (LinearMap.mulRight K a) b = b * IsNilpotent.exp a := by
  obtain ⟨n, hn⟩ := ha
  have hr : LinearMap.mulRight K a ^ n = 0 := by simp [LinearMap.pow_mulRight, hn]
  rw [IsNilpotent.exp_eq_sum hr, IsNilpotent.exp_eq_sum hn]
  simp [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.pow_mulRight,
    Finset.mul_sum, mul_smul_comm]

/-- The finite adjoint exponential agrees with genuine conjugation. -/
theorem exp_ad_apply {a : A} (ha : IsNilpotent a) (b : A) :
    IsNilpotent.exp (LieAlgebra.ad K A a) b =
      IsNilpotent.exp a * b * IsNilpotent.exp (-a) := by
  have had : LieAlgebra.ad K A a = LinearMap.mulLeft K a + LinearMap.mulRight K (-a) := by
    ext x
    simp [LieAlgebra.ad_apply, Ring.lie_def, sub_eq_add_neg]
  have hl : IsNilpotent (LinearMap.mulLeft K a) := by rwa [LinearMap.isNilpotent_mulLeft_iff]
  have hr : IsNilpotent (LinearMap.mulRight K (-a)) := by rw [LinearMap.isNilpotent_mulRight_iff]; exact ha.neg
  rw [had, IsNilpotent.exp_add_of_commute (LinearMap.commute_mulLeft_right a (-a)) hl hr]
  rw [Module.End.mul_apply, exp_mulRight_apply ha.neg, exp_mulLeft_apply ha, mul_assoc]

def expConjugate (a : A) : A →ₗ[K] A :=
  (LinearMap.mulLeft K (IsNilpotent.exp a)).comp
    (LinearMap.mulRight K (IsNilpotent.exp (-a)))

lemma expConjugate_apply (a b : A) :
    expConjugate (K := K) a b = IsNilpotent.exp a * b * IsNilpotent.exp (-a) := by
  simp [expConjugate, mul_assoc]

lemma expConjugate_eq_two {a : A} (ha : IsNilpotent a) (b : A)
    (hb : ⁅a, ⁅a, b⁆⁆ = 0) : expConjugate (K := K) a b = b + ⁅a,b⁆ := by
  have hb' : (LieAlgebra.ad K A a ^ 2) • b = 0 := by
    simpa only [Module.End.smul_def, pow_succ, pow_one, Module.End.mul_apply,
      LieAlgebra.ad_apply, pow_zero, Module.End.one_apply] using hb
  have h := IsNilpotent.exp_smul_eq_sum hb'
    (LieAlgebra.ad_nilpotent_of_nilpotent (R := K) ha)
  rw [Module.End.smul_def, exp_ad_apply ha] at h
  rw [expConjugate_apply]
  simpa [Finset.sum_range_succ, Module.End.smul_def, LieAlgebra.ad_apply] using h

lemma expConjugate_eq_three {a : A} (ha : IsNilpotent a) (b : A)
    (hb : ⁅a, ⁅a, ⁅a,b⁆⁆⁆ = 0) :
    expConjugate (K := K) a b = b + ⁅a,b⁆ + (1 / 2 : K) • ⁅a,⁅a,b⁆⁆ := by
  have hb' : (LieAlgebra.ad K A a ^ 3) • b = 0 := by
    simpa only [Module.End.smul_def, pow_succ', pow_one, Module.End.mul_apply,
      LieAlgebra.ad_apply, pow_zero, Module.End.one_apply] using hb
  have h := IsNilpotent.exp_smul_eq_sum hb'
    (LieAlgebra.ad_nilpotent_of_nilpotent (R := K) ha)
  rw [Module.End.smul_def, exp_ad_apply ha] at h
  rw [expConjugate_apply]
  simpa [Finset.sum_range_succ, Module.End.smul_def, LieAlgebra.ad_apply,
    pow_succ', Module.End.mul_apply, ← Rat.cast_smul_eq_qsmul K] using h

/-- Three exponential conjugations implement the Cartan reflection. -/
theorem reflection_conjugate (E F H T : A) (c : K)
    (hE : IsNilpotent E) (hF : IsNilpotent F)
    (hHE : ⁅H,E⁆ = (2 : K) • E) (hHF : ⁅H,F⁆ = -(2 : K) • F)
    (hEF : ⁅E,F⁆ = H) (hTE : ⁅T,E⁆ = c • E) (hTF : ⁅T,F⁆ = -c • F) :
    expConjugate (K := K) E
      (expConjugate (K := K) (-F) (expConjugate (K := K) E T)) = T - c • H := by
  have hET : ⁅E,T⁆ = -c • E := by rw [← lie_skew, hTE, neg_smul]
  have hFT : ⁅F,T⁆ = c • F := by rw [← lie_skew, hTF, neg_smul, neg_neg]
  have hEH : ⁅E,H⁆ = -(2 : K) • E := by rw [← lie_skew, hHE, neg_smul]
  have hFH : ⁅F,H⁆ = (2 : K) • F := by rw [← lie_skew, hHF, neg_smul, neg_neg]
  have hFE : ⁅F,E⁆ = -H := by rw [← lie_skew, hEF]
  have h1 : expConjugate (K := K) E T = T - c • E := by
    rw [expConjugate_eq_two hE T (by simp [hET]), hET, neg_smul, sub_eq_add_neg]
  have h2 : expConjugate (K := K) (-F) T = T - c • F := by
    rw [expConjugate_eq_two hF.neg T (by simp [neg_lie, hFT]), neg_lie, hFT]
    module
  have h3 : expConjugate (K := K) (-F) E = E + H - F := by
    rw [expConjugate_eq_three hF.neg E (by simp [neg_lie, hFE, hFH])]
    simp only [neg_lie, hFE, lie_neg, hFH]
    module
  have h4 : expConjugate (K := K) E H = H - (2 : K) • E := by
    rw [expConjugate_eq_two hE H (by simp [hEH]), hEH]
    module
  have h5 : expConjugate (K := K) E E = E := by
    rw [expConjugate_eq_two hE E (by simp), lie_self, add_zero]
  rw [h1, map_sub, map_smul, h2, h3]
  have heq : T - c • F - c • (E + H - F) = T - c • E - c • H := by module
  rw [heq, map_sub, map_sub, map_smul, map_smul, h1, h4, h5]
  module

end Algebra

section Module
variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [Module ℚ M]

/-- Local nilpotence on a finite vector space has a uniform exponent. -/
theorem isNilpotent_of_locallyNilpotent [FiniteDimensional K M]
    (T : Module.End K M) (hT : ∀ v : M, ∃ n : ℕ, (T ^ n) v = 0) : IsNilpotent T := by
  refine ⟨Module.finrank K M, ?_⟩
  ext v
  have hv : v ∈ T.maxGenEigenspace 0 := by
    simpa only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero] using hT v
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at hv
  simpa only [Module.End.mem_genEigenspace_nat, zero_smul, sub_zero, LinearMap.zero_apply, LinearMap.mem_ker] using hv

/-- A nilpotent exponential gives an actual linear automorphism. -/
def expEquiv (T : Module.End K M) (hT : IsNilpotent T) : M ≃ₗ[K] M where
  toLinearMap := IsNilpotent.exp T
  invFun := fun v => IsNilpotent.exp (-T) v
  left_inv v := by
    change (IsNilpotent.exp (-T) * IsNilpotent.exp T) v = v
    rw [IsNilpotent.exp_neg_mul_exp_self hT]
    rfl
  right_inv v := by
    change (IsNilpotent.exp T * IsNilpotent.exp (-T)) v = v
    rw [IsNilpotent.exp_mul_exp_neg_self hT]
    rfl

end Module
end BGG.WeightReflection


