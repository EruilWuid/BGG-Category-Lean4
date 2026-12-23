import BGG.Weight.WeylDiscriminant
import BGG.Weight.WeylDividedDifferenceEvaluation

/-! The longest actual divided difference has a degree-bounded polynomial of value one. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight WeylDimensionAlternant
open scoped Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "Φ" => rootSystem H
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "n₀" => weylLength H Δ w₀
local notation "D" => weylDividedDifference H Δ
local notation "ℓ" => weylLength H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

/-- The longest divided difference carries the sign of the Weyl action on its input. -/
theorem longest_dividedDifference_action (w : W) (p : A) :
    D w₀ (action H Δ w p) = (-1:K)^(ℓ w) • D w₀ p := by
  obtain ⟨a,ha,rfl⟩ := exists_weylReduced H Δ w
  rw [show ℓ (weylWord H Δ a) = a.length from ha]
  clear ha
  induction a generalizing p with
  | nil => simp [weylWord_nil]
  | cons i a ih =>
    rw [weylWord_cons,map_mul,Module.End.mul_apply]
    change D w₀ (reflect H Δ i (action H Δ (weylWord H Δ a) p)) = _
    rw [longest_dividedDifference_reflect,ih,List.length_cons,pow_succ,mul_smul,neg_one_smul]
    rw [smul_neg]

/-- Signed averaging multiplies the longest value by the order of the Weyl group. -/
theorem longest_dividedDifference_alternate (p : A) :
    D w₀ (alternate H Δ p) = (Nat.card W : K) • D w₀ p := by
  classical
  letI := Center.rootAutomorphism_finite (Φ)
  letI := Fintype.ofFinite W
  rw [alternate,map_sum]
  simp only [map_smul,longest_dividedDifference_action,weylLength_inv,smul_smul,← mul_pow,
    neg_mul_neg,one_mul,one_pow,one_smul,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,
    Nat.cast_smul_eq_nsmul]

/-- Every Weyl element gives a nonzero polynomial divided difference. -/
theorem weylDividedDifference_ne_zero (w : W) : D w ≠ 0 := by
  obtain ⟨a,ha,rfl⟩ := exists_weylReduced H Δ w
  rw [weylDividedDifference_eq_word H Δ a ha]
  exact dividedDifferenceWord_ne_zero_of_reduced H Δ a ha

/-- The discriminant has nonzero longest value. The proof uses signed averaging and invariant factorization. -/
theorem longest_dividedDifference_discriminant_ne_zero : D w₀ (discriminant H Δ) ≠ 0 := by
  classical
  letI := Center.rootAutomorphism_finite (Φ)
  obtain ⟨p,hp⟩ : ∃ p : A, D w₀ p ≠ 0 := by
    by_contra! h
    exact weylDividedDifference_ne_zero H Δ w₀ (LinearMap.ext h)
  have hcard : (Nat.card W : K) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := W)).ne'
  have h := longest_dividedDifference_alternate H Δ p
  have Hanti (i : Δ.support) : reflect H Δ i (alternate H Δ p) = -alternate H Δ p :=
    alternate_simple H Δ p i
  obtain ⟨q,hq,he⟩ := exists_invariant_factor H Δ _ Hanti
  intro hz
  rw [he,mul_comm (discriminant H Δ) q,weylDividedDifference_mul_invariant H Δ w₀ q _ hq,hz,mul_zero] at h
  exact smul_ne_zero hcard hp h.symm

/-- A scalar normalization of the actual discriminant has longest divided difference exactly one. -/
theorem exists_normalized_discriminant : ∃ p : A, p.totalDegree ≤ n₀ ∧ D w₀ p = 1 := by
  have hd : (discriminant H Δ).totalDegree ≤ n₀ := by
    rw [weylLength_eq_rootWords_length,RootWords.length_longest_eq_card]
    exact discriminant_totalDegree_le H Δ
  have hdeg := weylDividedDifference_totalDegree_le H Δ w₀ (discriminant H Δ)
  let r := (D w₀ (discriminant H Δ)).coeff 0
  have hr : D w₀ (discriminant H Δ) = MvPolynomial.C r :=
    (totalDegree_eq_zero_iff_eq_C (p := D w₀ (discriminant H Δ))).mp (by omega)
  have hr0 : r ≠ 0 := by
    intro h
    exact longest_dividedDifference_discriminant_ne_zero H Δ (by simpa [h] using hr)
  refine ⟨r⁻¹ • discriminant H Δ,(totalDegree_smul_le _ _).trans hd,?_⟩
  rw [map_smul,hr,Algebra.smul_def]
  change MvPolynomial.C r⁻¹ * MvPolynomial.C r = 1
  rw [← map_mul,inv_mul_cancel₀ hr0,map_one]

end BGG.Center.WeylReflectionPolynomial
