import BGG.Weight.LongestWeylRho
import BGG.Weight.WeylInversions

/-! Longest-element inversion complements and the existence of an actual simple left ascent. -/
noncomputable section
namespace BGG.RootWords
open scoped Classical
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced] [Fintype ι] (B : P.Base)

/-- Left multiplication by the longest element complements the actual inversion set. -/
theorem inversions_longest_mul (w : P.weylGroup) :
    inversions P B (longest P B * w) = positiveRoots P B \ inversions P B w := by
  classical
  ext i
  rw [Finset.mem_sdiff,mem_inversions,mem_inversions]
  change (B.IsPos i ∧ ¬ B.IsPos (P.weylGroupToPerm (longest P B) (P.weylGroupToPerm w i))) ↔
    i ∈ positiveRoots P B ∧ ¬ (B.IsPos i ∧ ¬ B.IsPos (P.weylGroupToPerm w i))
  rw [sign_of_max_length P B _ (length_longest P B) (P.weylGroupToPerm w i)]
  simp only [positiveRoots, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  tauto

/-- Left longest multiplication subtracts the actual word length from the maximum. -/
theorem length_longest_mul (w : P.weylGroup) :
    length P B (longest P B * w) = length P B (longest P B) - length P B w := by
  rw [length_eq_card_inversions, inversions_longest_mul, length_longest_eq_card,
    length_eq_card_inversions, Finset.card_sdiff_of_subset]
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((mem_inversions P B w i).mp hi).1⟩

/-- Inversion transfers the complement formula to right multiplication. -/
theorem length_mul_longest (w : P.weylGroup) :
    length P B (w * longest P B) = length P B (longest P B) - length P B w := by
  calc
    _ = length P B ((w * longest P B)⁻¹) := (length_inv P B _).symm
    _ = _ := by rw [mul_inv_rev,longest_inv,length_longest_mul,length_inv]
end BGG.RootWords

namespace BGG.Weight
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Identify the two actual simple-word length definitions via their inversion sets. -/
theorem weylLength_eq_rootWords_length (w : (rootSystem H).weylGroup) :
    weylLength H Δ w = RootWords.length (rootSystem H) Δ w := by
  rw [weylLength_eq_card_inversions,RootWords.length_eq_card_inversions] <;>
  rfl

theorem weylLength_longest_mul (w : (rootSystem H).weylGroup) :
    weylLength H Δ (RootWords.longest (rootSystem H) Δ * w) =
      weylLength H Δ (RootWords.longest (rootSystem H) Δ) - weylLength H Δ w := by
  simp only [weylLength_eq_rootWords_length, RootWords.length_longest_mul]

theorem weylLength_mul_longest (w : (rootSystem H).weylGroup) :
    weylLength H Δ (w * RootWords.longest (rootSystem H) Δ) =
      weylLength H Δ (RootWords.longest (rootSystem H) Δ) - weylLength H Δ w := by
  simp only [weylLength_eq_rootWords_length, RootWords.length_mul_longest]

/-- Every element below maximum length admits an actual simple left ascent of exactly one. -/
theorem exists_simple_left_ascent (w : (rootSystem H).weylGroup)
    (h : weylLength H Δ w < weylLength H Δ (RootWords.longest (rootSystem H) Δ)) :
    ∃ i : Δ.support, weylLength H Δ (weylSimple H Δ i * w) = weylLength H Δ w + 1 := by
  let w₀ := RootWords.longest (rootSystem H) Δ
  have hne : w * w₀ ≠ 1 := by
    intro he
    have hlen := weylLength_mul_longest H Δ w
    change weylLength H Δ (w * w₀) = weylLength H Δ w₀ - weylLength H Δ w at hlen
    rw [he,weylLength_one] at hlen
    change weylLength H Δ w < weylLength H Δ w₀ at h
    omega
  obtain ⟨i,hi⟩ := exists_weylLength_left_descent H Δ (w * w₀) hne
  rw [← mul_assoc] at hi
  change weylLength H Δ ((weylSimple H Δ i * w) * RootWords.longest (rootSystem H) Δ) <
    weylLength H Δ (w * RootWords.longest (rootSystem H) Δ) at hi
  rw [weylLength_mul_longest,weylLength_mul_longest] at hi
  refine ⟨i, ?_⟩
  rcases weylLength_simple_mul H Δ w i with ha | ha <;> omega
end BGG.Weight
