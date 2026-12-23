import BGG.Verma.FiniteWeylCharacter
import BGG.Weight.LongestWeylRho

/-! The three product forms of the Weyl denominator in the convention of §2.3. -/
noncomputable section
namespace BGG.Verma.WeylDenominatorForms

open FiniteWeylCharacter BGG.Weight
open LieAlgebra.IsKilling BGG.Lie.RootTriangular Module BGG.FiniteCharacter
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BGG.Verma.simpleLieRingModule BGG.Verma.simpleLieModule
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "Φ" => rootSystem H
local notation "P" => RootWords.positiveRoots (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "V" => H →ₗ[K] K
local notation "len" => RootWords.length (rootSystem H) Δ
local notation "ρ" => Center.rho H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

attribute [local instance] FiniteWeylCharacter.convolutionRing
local notation "incl" => toFormal (K := K) Δ.linearIndepOn_root

/-- Product of exponentials of individual weights. -/
theorem prod_exp {I : Type*} (s : Finset I) (f : I → V) :
    (∏ i ∈ s, exp (f i)) = exp (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,exp_zero]
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,exp_mul]

/-- The denominator q in the book includes the exponential of rho. -/
def q : AddMonoidAlgebra ℤ V := exp (ρ) * denominator H Δ

/-- Rho is the sum of the half roots. -/
theorem sum_half_roots :
    (∑ a ∈ P, (2 : K)⁻¹ • (Φ).root a) = ρ := by
  have hs : (∑ a ∈ P, (Φ).root a) = ρ + ρ := positiveRootSum_eq_rho_add H Δ
  rw [← Finset.smul_sum,hs,← two_smul K,inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]

/-- The original symmetric product of half-root exponentials. -/
theorem q_eq_half_product :
    q H Δ = ∏ a ∈ P, (exp ((2 : K)⁻¹ • (Φ).root a) - exp (-((2 : K)⁻¹ • (Φ).root a))) := by
  have he := prod_exp H (P) (fun a => (2 : K)⁻¹ • (Φ).root a)
  rw [sum_half_roots] at he
  rw [q,denominator,← he,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  have hh : (2 : K)⁻¹ • (Φ).root a + -(Φ).root a = -((2 : K)⁻¹ • (Φ).root a) := by
    rw [← sub_eq_add_neg,sub_eq_iff_eq_add]
    have h₂ : (2 : K)⁻¹ • (Φ).root a + (2 : K)⁻¹ • (Φ).root a = (Φ).root a := by
      rw [← two_smul K,smul_inv_smul₀ (by norm_num : (2 : K) ≠ 0)]
    conv_rhs => rhs; rw [← h₂]
    abel
  rw [mul_sub,mul_one,exp_mul,hh]

/-- The exercise's equivalent product using the positive roots and minus rho. -/
theorem q_eq_positive_product :
    q H Δ = exp (-(ρ)) * ∏ a ∈ P, (exp ((Φ).root a) - 1) := by
  have he : (∏ a ∈ P, exp ((Φ).root a)) = exp (ρ + ρ) := by
    rw [prod_exp]
    exact congrArg exp (positiveRootSum_eq_rho_add H Δ)
  have hf (a : H.root) : exp ((Φ).root a) - 1 =
      exp ((Φ).root a) * (1 - exp (-(Φ).root a)) := by
    rw [mul_sub,mul_one,exp_mul,add_neg_cancel,exp_zero]
  simp_rw [hf]
  rw [Finset.prod_mul_distrib,he,← mul_assoc,exp_mul,neg_add_cancel_left]
  rfl

private theorem cancel_right {A : Type*} [CommRing A] (x y z : A) (h : z*y = 1) :
    x*y*z = x := by rw [mul_assoc,mul_comm y z,h,mul_one]

private theorem mul_right {A : Type*} [CommRing A] (x y z w : A) (h : x*y = z) :
    x*(y*w) = z*w := by rw [← mul_assoc,h]

/-- In the bounded character ring, q cancels the full Kostant partition function. -/
theorem q_mul_partition :
    incl (q H Δ) * partitionElement H Δ = FormalCharacter.exponential (ρ) := by
  rw [q,map_mul,toFormal_exp,toFormal_denominator]
  exact cancel_right _ _ _ (PartitionDenominator.partition_mul_denominator H Δ)

/-- Multiplying the character of any Verma module by q leaves just its shifted exponential. -/
theorem q_mul_verma (lam : V) :
    incl (q H Δ) * characterElement H Δ lam = FormalCharacter.exponential (lam + ρ) := by
  rw [characterElement_eq_partition_mul,add_comm lam,← FormalCharacter.exponential_mul]
  exact mul_right (A := FormalCharacter (K := K) (fun i : Δ.support => (Φ).root i))
    (incl (q H Δ)) (partitionElement H Δ) (FormalCharacter.exponential (ρ))
    (FormalCharacter.exponential lam) (q_mul_partition H Δ)

end BGG.Verma.WeylDenominatorForms
