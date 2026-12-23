import BGG.Weight.LongestWeyl
import BGG.Weight.ExteriorRootWeights

noncomputable section
namespace BGG.RootWords
open scoped Classical BigOperators
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced]
  [Fintype ι] (B : P.Base)

def positiveRoots : Finset ι := Finset.univ.filter B.IsPos

theorem inversions_longest : inversions P B (longest P B) = positiveRoots P B := by
  ext i
  simp only [positiveRoots, mem_inversions, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨And.left, fun hi => ⟨hi, fun hp => (sign_of_max_length P B _ (length_longest P B) i).mp hp hi⟩⟩

theorem length_longest_eq_card : length P B (longest P B) = (positiveRoots P B).card := by
  rw [length_eq_card_inversions, inversions_longest]

theorem longest_inv : (longest P B)⁻¹ = longest P B := by
  apply (existsUnique_longest P B).unique _ (length_longest P B)
  intro v
  rw [length_inv]
  exact length_longest P B v

/-- A simple reflection permutes the other positive roots. -/
theorem positiveRoots_erase_image (i : B.support) :
    ((positiveRoots P B).erase i.val).image (P.reflectionPerm i) =
      (positiveRoots P B).erase i.val := by
  have closed (a : ι) (ha : a ∈ (positiveRoots P B).erase i.val) :
      P.reflectionPerm i a ∈ (positiveRoots P B).erase i.val := by
    simp only [positiveRoots, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have hp := ha.2.reflectionPerm i.property ha.1
    exact ⟨(simple_isPos_iff P B hp i).mp (by simpa using ha.2), hp⟩
  ext a
  constructor
  · intro ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    exact closed j hj
  · intro ha
    exact Finset.mem_image.mpr ⟨_, closed a ha, by simp⟩

end BGG.RootWords

namespace BGG.Weight
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.RootWords
open scoped Classical BigOperators
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "P" => rootSystem H
local notation "ρ" => BGG.Center.rho H Δ

/-- Twice the coroot-normalized rho is the sum of all positive roots. -/
theorem positiveRootSum_eq_rho_add : rootSubsetSum P (positiveRoots P Δ) = ρ + ρ := by
  apply (BGG.Center.cartanBasis H Δ).ext
  intro i
  rw [BGG.Center.cartanBasis_apply]
  letI : DecidableEq H.root := Classical.decEq _; let S := (positiveRoots P Δ).erase i.val
  have hfix : (rootSystem H).reflection i (rootSubsetSum P S) = rootSubsetSum P S := by
    exact (rootSubsetSum_reflection_image P Δ S i).symm.trans (congrArg (rootSubsetSum P) (positiveRoots_erase_image P Δ i))
  have hc : (rootSystem H).coroot i = (generatorBasis H Δ).h' i :=
    (Subtype.ext (generatorBasis_h H Δ i)).symm
  rw [RootPairing.reflection_apply, sub_eq_self] at hfix
  have hz := (smul_eq_zero.mp hfix).resolve_right ((rootSystem H).ne_zero i)
  have hzero : rootSubsetSum P S ((generatorBasis H Δ).h' i) = 0 := by
    simpa only [RootPairing.coroot', LinearMap.flip_apply, rootSystem_toLinearMap_apply, hc] using hz
  have hmem : i.val ∈ positiveRoots P Δ := by simp [positiveRoots, Δ.isPos_of_mem_support i.property]
  have he : (rootSystem H).root i + rootSubsetSum P S = rootSubsetSum P (positiveRoots P Δ) :=
    Finset.add_sum_erase _ _ hmem
  have htwo : (rootSystem H).root i ((generatorBasis H Δ).h' i) = 2 := by
    have h := (rootSystem H).coroot_root_two i.val
    simpa only [RootPairing.coroot', LinearMap.flip_apply, rootSystem_toLinearMap_apply, hc] using h
  rw [← he, LinearMap.add_apply, hzero, add_zero, htwo, LinearMap.add_apply, BGG.Center.rho_coroot]
  norm_num

/-- The longest element takes rho to its negative. -/
theorem longest_smul_rho : longest P Δ • ρ = -ρ := by
  have h := rootSubsetSum_inverse_inversions_rho H Δ (longest P Δ)
  rw [longest_inv, inversions_longest, positiveRootSum_eq_rho_add] at h
  calc longest P Δ • ρ = ρ - (ρ - longest P Δ • ρ) := by abel
       _ = -ρ := by rw [← h]; abel

end BGG.Weight
