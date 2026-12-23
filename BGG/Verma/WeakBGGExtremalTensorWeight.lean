import BGG.Weight.ExteriorRootWeights
import BGG.Verma.FiniteDotWeights
import BGG.Verma.RootPartitionIndex

/-! Extremal tensor weights: the finite-simple label and exterior root subset are both forced. -/
noncomputable section
namespace BGG.WeakBGGExtremalTensorWeight
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.RootWords
open scoped Classical BigOperators
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "P" => rootSystem H
local notation "ρ" => Center.rho H Δ

/-- A transformed inversion sum minimizes rational root height among all positive-root subsets. -/
theorem inversion_height_min (f : (H →ₗ[K] K) →+ ℚ)
    (hf : ∀ a, f ((rootSystem H).root a) = (Δ.height a : ℚ)) (g : (rootSystem H).weylGroup)
    (S : Finset H.root) (hS : ∀ j ∈ S, Δ.IsPos j) :
    f (g • rootSubsetSum P (inversions P Δ g)) ≤ f (g • rootSubsetSum P S) := by
  classical
  let v := fun j : H.root => f (g • (rootSystem H).root j)
  have hv (j : H.root) : v j = (Δ.height ((rootSystem H).weylGroupToPerm g j) : ℚ) := by
    change f (g • (rootSystem H).root j) = _
    rw [RootPairing.weylGroup_apply_root,hf] <;> rfl
  have h (j : H.root) :
      (if j ∈ inversions P Δ g then v j else 0) ≤ (if j ∈ S then v j else 0) := by
    by_cases hi : j ∈ inversions P Δ g <;> by_cases hs : j ∈ S
    · simp [hi,hs]
    · have hn := ((mem_inversions P Δ g j).mp hi).2
      rw [RootPairing.Base.isPos_iff] at hn
      have hz := Δ.height_ne_zero ((rootSystem H).weylGroupToPerm g j)
      simp only [hi,hs,if_true,if_false,hv]
      exact_mod_cast (show Δ.height ((rootSystem H).weylGroupToPerm g j) ≤ 0 by omega)
    · have hp : Δ.IsPos ((rootSystem H).weylGroupToPerm g j) := by
        by_contra h
        exact hi ((mem_inversions P Δ g j).mpr ⟨hS j hs,h⟩)
      simp only [hi,hs,if_false,if_true,hv]
      exact_mod_cast (show 0 ≤ Δ.height ((rootSystem H).weylGroupToPerm g j) from le_of_lt hp)
    · simp [hi,hs]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  change f (g.val.weightEquiv (∑ j ∈ inversions P Δ g, (rootSystem H).root j)) ≤
    f (g.val.weightEquiv (∑ j ∈ S, (rootSystem H).root j))
  simp only [map_sum]; change (∑ j ∈ inversions P Δ g, v j) ≤ ∑ j ∈ S, v j; simpa only [← Finset.sum_filter, Finset.filter_univ_mem] using hh

/-- The dot-orbit weight in an exterior-weight plus finite highest-weight decomposition has
only the extremal ordinary weight and the inverse inversion subset. -/
theorem extremal_decomposition (lam ν : H →ₗ[K] K) (w : (rootSystem H).weylGroup) (S : Finset H.root)
    (hS : ∀ j ∈ S, Δ.IsPos j)
    (hle : WeightLE (k := K) (fun j : Δ.support => (rootSystem H).root j) (w⁻¹ • ν) lam)
    (he : ν - rootSubsetSum P S = Center.dotAction H Δ w.val lam) :
    ν = w • lam ∧ S = inversions P Δ w⁻¹ := by
  classical
  let I := inversions P Δ w⁻¹
  have hdot : ν - rootSubsetSum P S = w • lam - rootSubsetSum P I := by
    rw [he, show rootSubsetSum P I = _ from Weight.rootSubsetSum_inverse_inversions_rho H Δ w]
    change w • (lam + ρ) - ρ = w • lam - (ρ - w • ρ)
    rw [smul_add]
    abel
  have hdiff : lam - w⁻¹ • ν = w⁻¹ • rootSubsetSum P I - w⁻¹ • rootSubsetSum P S := by
    have h := congrArg (fun x : H →ₗ[K] K => w⁻¹ • x) hdot
    simp only [smul_sub,inv_smul_smul] at h
    rw [eq_add_of_sub_eq h]
    abel
  obtain ⟨f,hf⟩ := exists_root_height_functional P Δ
  have hmin := inversion_height_min H Δ f hf w⁻¹ S hS
  have hnon : f (lam - w⁻¹ • ν) ≤ 0 := by
    rw [hdiff,map_sub]
    exact sub_nonpos.mpr hmin
  obtain ⟨c,hc⟩ := hle
  have hsum : f (lam - w⁻¹ • ν) = ∑ j : Δ.support, (c j : ℚ) := by
    rw [hc, Verma.positiveCombination_eq_finite_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.cast_smul_eq_nsmul K,map_nsmul,hf,Δ.height_one_of_mem_support j.property]
    simp
  rw [hsum] at hnon
  have hc0 : c = 0 := by
    ext j
    have hj := Finset.single_le_sum (s := Finset.univ) (f := fun k : Δ.support => (c k : ℚ))
      (fun k _ => Nat.cast_nonneg _) (Finset.mem_univ j)
    have hj0 : (c j : ℚ) = 0 := le_antisymm (hj.trans hnon) (Nat.cast_nonneg _)
    exact_mod_cast hj0
  rw [hc0,map_zero,sub_eq_zero] at hc
  have hv : ν = w • lam := by rw [hc,smul_inv_smul]
  refine ⟨hv,rootSubsetSum_inverse_inversions_unique P Δ w S hS ?_⟩
  rw [hv] at hdot
  exact sub_right_injective hdot

attribute [local instance] Verma.simpleLieRingModule Verma.simpleLieModule

/-- The upper-weight hypothesis is automatic for an occurring weight of a finite dominant simple. -/
theorem finite_simple_decomposition [IsAlgClosed K] (lam ν : H →ₗ[K] K)
    (hlam : DominantIntegral H Δ lam) (w : (rootSystem H).weylGroup) (S : Finset H.root)
    (hS : ∀ j ∈ S, Δ.IsPos j)
    (hν : weightCharacter (M := Verma.SimpleQuotient H Δ lam) ν ≠ 0)
    (he : ν - rootSubsetSum P S = Center.dotAction H Δ w.val lam) :
    ν = w • lam ∧ S = inversions P Δ w⁻¹ := by
  letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ lam hlam
  refine extremal_decomposition H Δ lam ν w S hS ?_ he
  by_contra h
  apply hν
  rw [← WeightReflection.weightCharacter_weyl H w⁻¹ ν]
  exact Verma.simple_character_eq_zero_of_not_le H Δ lam _ h
end BGG.WeakBGGExtremalTensorWeight
