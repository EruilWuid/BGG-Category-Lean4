import BGG.Weight.RootSubsetSums

/-! The root-subset statement underlying Humphreys Section 6.4.
No exterior-power module or multiplicity theorem is asserted here. -/
noncomputable section
namespace BGG.Weight
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.RootWords
open scoped Classical BigOperators
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "P" => rootSystem H
local notation "ρ" => BGG.Center.rho H Δ

/-- The actual coroot-normalized rho satisfies the simple reflection formula. -/
theorem reflection_rho (i : Δ.support) :
    (rootSystem H).reflection i ρ = ρ - (rootSystem H).root i := by
  have hc : (rootSystem H).coroot i = (generatorBasis H Δ).h' i :=
    (Subtype.ext (generatorBasis_h H Δ i)).symm
  simp only [RootPairing.reflection_apply, RootPairing.coroot', LinearMap.flip_apply,
    rootSystem_toLinearMap_apply, hc, BGG.Center.rho_coroot, one_smul]

/-- The inverse-inversion sum for a minimal actual word is rho minus its image. -/
theorem rootSubsetSum_inverse_word (a : List Δ.support)
    (hmin : ∀ b : List Δ.support, word P Δ b = word P Δ a → a.length ≤ b.length) :
    rootSubsetSum P (inversions P Δ (word P Δ a)⁻¹) =
      ρ - (word P Δ a) • ρ := by
  induction a with
  | nil => simp [rootSubsetSum]
  | cons i a ih =>
    have hp := minimal_head_positive P Δ i a hmin
    have ht := minimal_tail P Δ i a hmin
    rw [word_cons, mul_inv_rev, simple_inv,
      rootSubsetSum_inversions_mul_simple P Δ _ i hp, ih ht]
    rw [map_sub, reflection_rho H Δ i, mul_smul]
    change (rootSystem H).root i + (ρ - (rootSystem H).root i - (rootSystem H).reflection i ((word P Δ a) • ρ)) =
      ρ - (rootSystem H).reflection i ((word P Δ a) • ρ)
    abel

/-- The inversion sum is the displacement of the actual rho under the Weyl action. -/
theorem rootSubsetSum_inverse_inversions_rho (w : (rootSystem H).weylGroup) :
    rootSubsetSum P (inversions P Δ w⁻¹) = ρ - w • ρ := by
  obtain ⟨a, ha, hm⟩ := exists_minimal_word P Δ w
  have h := rootSubsetSum_inverse_word H Δ a (by
    intro b hb
    exact hm b (hb.trans ha))
  simpa only [ha] using h

/-- A positive-root subset with the special rho displacement is the inverse inversion set. -/
theorem positive_subset_sum_rho_unique (w : (rootSystem H).weylGroup) (S : Finset H.root)
    (hS : ∀ j ∈ S, Δ.IsPos j) (hs : rootSubsetSum P S = ρ - w • ρ) :
    S = inversions P Δ w⁻¹ := by
  apply rootSubsetSum_inverse_inversions_unique P Δ w S hS
  exact hs.trans (rootSubsetSum_inverse_inversions_rho H Δ w).symm

/-- Such a positive-root subset has cardinality equal to the true minimum word length. -/
theorem positive_subset_sum_rho_card (w : (rootSystem H).weylGroup) (S : Finset H.root)
    (hS : ∀ j ∈ S, Δ.IsPos j) (hs : rootSubsetSum P S = ρ - w • ρ) :
    S.card = length P Δ w := by
  rw [positive_subset_sum_rho_unique H Δ w S hS hs]
  exact (length_eq_card_inverse_inversions P Δ w).symm

end BGG.Weight

