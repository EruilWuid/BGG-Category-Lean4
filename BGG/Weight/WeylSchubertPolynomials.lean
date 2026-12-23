import BGG.Weight.WeylDividedDifferenceTop

/-! The actual divided-difference polynomial representatives and their triangular evaluations. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "R" => ordinaryInvariants H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "Φ" => rootSystem H
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "n₀" => weylLength H Δ w₀
local notation "D" => weylDividedDifference H Δ
local notation "len" => weylLength H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

theorem weylLength_le_longest (w : W) : len w ≤ n₀ := by
  rw [weylLength_eq_rootWords_length H Δ w,weylLength_eq_rootWords_length H Δ w₀]
  exact RootWords.length_longest (Φ) Δ w

theorem eq_longest_of_length_eq (w : W) (h : len w = n₀) : w = w₀ := by
  have hz : len (w*w₀) = 0 := by rw [weylLength_mul_longest,h,Nat.sub_self]
  have he := (weylLength_eq_zero_iff H Δ _).mp hz
  exact (mul_eq_one_iff_eq_inv.mp he).trans (RootWords.longest_inv (Φ) Δ)

/-- The divided differences are also linear over the actual ordinary invariant algebra. -/
def invariantLinearDividedDifference (w : W) : A →ₗ[R] A where
  toFun := D w
  map_add' := (D w).map_add
  map_smul' r p := weylDividedDifference_mul_invariant H Δ w r.val p r.property

theorem weylDividedDifference_one (p : A) : D (1 : W) p = p := by
  have h := weylDividedDifference_eq_word H Δ [] (show WeylReduced H Δ [] from by simp [WeylReduced])
  have he : D (1:W) = dividedDifferenceWord H Δ [] := h
  rw [he,dividedDifferenceWord_nil]

/-- Fix one normalized top polynomial obtained from the actual coroot discriminant. -/
def normalizedDiscriminant : A := (exists_normalized_discriminant H Δ).choose

theorem normalizedDiscriminant_degree : (normalizedDiscriminant H Δ).totalDegree ≤ n₀ :=
  (exists_normalized_discriminant H Δ).choose_spec.1

theorem normalizedDiscriminant_top : D w₀ (normalizedDiscriminant H Δ) = 1 :=
  (exists_normalized_discriminant H Δ).choose_spec.2

/-- The representative for the label `w` is obtained by applying its longest-complement operator. -/
def schubertPolynomial (w : W) : A := D (w⁻¹*w₀) (normalizedDiscriminant H Δ)

theorem schubertPolynomial_degree (w : W) : (schubertPolynomial H Δ w).totalDegree ≤ len w := by
  have h := weylDividedDifference_totalDegree_le H Δ (w⁻¹*w₀) (normalizedDiscriminant H Δ)
  rw [weylLength_mul_longest,weylLength_inv] at h
  have hw := weylLength_le_longest H Δ w
  have hp := normalizedDiscriminant_degree H Δ
  change (schubertPolynomial H Δ w).totalDegree ≤ _ at h
  omega

/-- A degree-at-least operator evaluates the corresponding representative by the Kronecker rule. -/
theorem dividedDifference_schubertPolynomial (v w : W) (h : len w ≤ len v) :
    D v (schubertPolynomial H Δ w) = if v=w then 1 else 0 := by
  let t := w⁻¹*w₀
  have ht : len t = n₀ - len w := by rw [show t = w⁻¹*w₀ from rfl,weylLength_mul_longest,weylLength_inv]
  have hwt : w*t = w₀ := by rw [show t = w⁻¹*w₀ from rfl,← mul_assoc,mul_inv_cancel,one_mul]
  have hw := weylLength_le_longest H Δ w
  change ((D v).comp (D t)) (normalizedDiscriminant H Δ) = _
  rw [weylDividedDifference_comp]
  by_cases he : len (v*t) = len v+len t
  · have hv := weylLength_le_longest H Δ (v*t)
    have hlen : len (v*t) = n₀ := by omega
    have hp := eq_longest_of_length_eq H Δ _ hlen
    have hEq : v=w := mul_right_cancel (hp.trans hwt.symm)
    rw [if_pos he,if_pos hEq,hp,normalizedDiscriminant_top]
  · have hEq : v ≠ w := by
      intro hv
      apply he
      rw [hv,hwt,ht]
      omega
    rw [if_neg he,if_neg hEq,LinearMap.zero_apply]

/-- When all longer operators vanish on a polynomial, the values at the frontier are invariant. -/
theorem dividedDifference_mem_invariants_of_longer_zero (v : W) (p : A)
    (h : ∀ w : W, len v < len w → D w p = 0) : D v p ∈ R := by
  apply (mem_ordinaryInvariants H Δ _).mpr
  intro i
  apply (dividedDifference_eq_zero_iff H Δ i _).mp
  let s := weylSimple H Δ i
  rw [← weylDividedDifference_simple H Δ i]
  change ((D s).comp (D v)) p = 0
  rw [weylDividedDifference_comp]
  split_ifs with hl
  · apply h
    have hs : len s = 1 := weylLength_simple H Δ i
    omega
  · rfl

end BGG.Center.WeylReflectionPolynomial
