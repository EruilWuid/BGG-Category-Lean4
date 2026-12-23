import BGG.Weight.RootPairingLength
import BGG.Weight.IntegralRootBase

/-! Reflection transport and uniqueness of inversion subset sums, as used in
Humphreys, Section 6.4. The half-sum identity is not established here. -/
noncomputable section
namespace BGG.RootWords
open Module
open scoped Classical BigOperators
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced]
  [Fintype ι] (B : P.Base)
local notation "W" => P.weylGroup
local notation "σ" => P.weylGroupToPerm

/-- The sum of an actual finite subset of roots. -/
def rootSubsetSum (S : Finset ι) : M := ∑ j ∈ S, P.root j

/-- Reflection transports the entire erased inversion set, not just its cardinality. -/
theorem inversions_erase_image (w : W) (i : B.support) :
    ((inversions P B w).erase i.val).image (P.reflectionPerm i) =
      (inversions P B (w * simple P B i)).erase i.val := by
  ext j
  constructor
  · intro hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact inversions_erase_transport P B w i k hk
  · intro hj
    refine Finset.mem_image.mpr ⟨P.reflectionPerm i j, ?_, by simp⟩
    have h := inversions_erase_transport P B (w * simple P B i) i j hj
    simpa only [mul_assoc, simple_mul_self, mul_one] using h

/-- If the simple-root image is positive, insert that simple root after reflection. -/
theorem inversions_mul_simple_eq_insert_image (w : W) (i : B.support)
    (hp : B.IsPos (σ w i)) :
    inversions P B (w * simple P B i) =
      insert i.val ((inversions P B w).image (P.reflectionPerm i)) := by
  have hn : i.val ∉ inversions P B w := by
    intro hm
    exact ((mem_inversions P B w i).mp hm).2 hp
  have hm := (simple_mem_inversions_mul_iff P B w i).mpr hp
  have he := inversions_erase_image P B w i
  rw [Finset.erase_eq_of_notMem hn] at he
  rw [he, Finset.insert_erase hm]

/-- A linear reflection commutes with the root-subset sum. -/
theorem rootSubsetSum_reflection_image (S : Finset ι) (i : B.support) :
    rootSubsetSum P (S.image (P.reflectionPerm i)) =
      P.reflection i (rootSubsetSum P S) := by
  classical
  unfold rootSubsetSum
  rw [Finset.sum_image]
  · simp only [RootPairing.root_reflectionPerm, map_sum]
  · intro a ha b hb hab
    exact (P.reflectionPerm i).injective hab

/-- The root-sum version of the inversion-set recursion. -/
theorem rootSubsetSum_inversions_mul_simple (w : W) (i : B.support)
    (hp : B.IsPos (σ w i)) :
    rootSubsetSum P (inversions P B (w * simple P B i)) =
      P.root i + P.reflection i (rootSubsetSum P (inversions P B w)) := by
  have hn : i.val ∉ (inversions P B w).image (P.reflectionPerm i) := by
    have he := inversions_erase_image P B w i
    have hni : i.val ∉ inversions P B w := by
      intro hm
      exact ((mem_inversions P B w i).mp hm).2 hp
    rw [Finset.erase_eq_of_notMem hni] at he
    rw [he]
    exact Finset.notMem_erase _ _
  rw [inversions_mul_simple_eq_insert_image P B w i hp]
  change (∑ j ∈ insert i.val _, P.root j) = _
  rw [Finset.sum_insert hn]
  rw [← rootSubsetSum, rootSubsetSum_reflection_image P B]

/-- Root height extends to a rational additive functional on the ambient root space. -/
theorem exists_root_height_functional [P.IsRootSystem] :
    ∃ f : M →+ ℚ, ∀ a, f (P.root a) = (B.height a : ℚ) := by
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℚ
    (show (1 : K) ≠ 0 from one_ne_zero)
  let F : M →ₗ[K] K := B.toWeightBasis.constr K (fun _ => 1)
  have hF (a : B.support) : F (P.root a) = 1 := by
    simpa only [F, ← B.toWeightBasis_apply a] using
      Module.Basis.constr_basis B.toWeightBasis K (fun _ => (1 : K)) a
  let f : M →+ ℚ := g.toAddMonoidHom.comp F.toAddMonoidHom
  refine ⟨f, ?_⟩
  intro a
  obtain ⟨c, hc, -, he⟩ := B.exists_root_eq_sum_int a
  rw [B.height_eq_sum he, he, map_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro b hb
  change g (F (c b • P.root b)) = (c b : ℚ)
  rw [map_zsmul, map_zsmul, hF ⟨b, hb⟩, hg]
  simp

/-- A positive-root subset is uniquely determined if its sum is an inversion sum. -/
theorem rootSubsetSum_inversions_unique [P.IsRootSystem] (w : W) (S : Finset ι)
    (hS : ∀ j ∈ S, B.IsPos j)
    (heq : rootSubsetSum P S = rootSubsetSum P (inversions P B w)) :
    S = inversions P B w := by
  classical
  obtain ⟨f, hf⟩ := exists_root_height_functional P B
  let v : ι → ℚ := fun j => f (w • P.root j)
  have hv (j : ι) : v j = (B.height (σ w j) : ℚ) := by
    dsimp [v]
    rw [RootPairing.weylGroup_apply_root, hf]
    rfl
  have hneg (j : ι) (hj : j ∈ inversions P B w) : v j < 0 := by
    have hn := ((mem_inversions P B w j).mp hj).2
    have hz := B.height_ne_zero (σ w j)
    rw [RootPairing.Base.isPos_iff] at hn
    rw [hv]
    exact_mod_cast (show B.height (σ w j) < 0 by omega)
  have hpos (j : ι) (hj : B.IsPos j) (hn : j ∉ inversions P B w) : 0 < v j := by
    have hp : B.IsPos (σ w j) := by
      by_contra h
      exact hn ((mem_inversions P B w j).mpr ⟨hj, h⟩)
    rw [hv]
    exact_mod_cast hp
  have hs : (∑ j ∈ S, v j) = ∑ j ∈ inversions P B w, v j := by
    have h := congrArg (fun x : M => f (w • x)) heq
    change f (w.val.weightEquiv (∑ j ∈ S, P.root j)) =
      f (w.val.weightEquiv (∑ j ∈ inversions P B w, P.root j)) at h
    change (∑ j ∈ S, f (w.val.weightEquiv (P.root j))) =
      ∑ j ∈ inversions P B w, f (w.val.weightEquiv (P.root j))
    simpa only [map_sum] using h
  have hle (j : ι) (hj : j ∈ Finset.univ) :
      (if j ∈ inversions P B w then v j else 0) ≤
        (if j ∈ S then v j else 0) := by
    by_cases hi : j ∈ inversions P B w <;> by_cases ht : j ∈ S
    · simp [hi, ht]
    · simpa [hi, ht] using (hneg j hi).le
    · simpa [hi, ht] using (hpos j (hS j ht) hi).le
    · simp [hi, ht]
  have he : (∑ j : ι, if j ∈ inversions P B w then v j else 0) =
      ∑ j : ι, if j ∈ S then v j else 0 := by
    simpa only [← Finset.sum_filter, Finset.filter_univ_mem] using hs.symm
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp he
  ext j
  have hj := hall j (Finset.mem_univ j)
  by_cases hi : j ∈ inversions P B w <;> by_cases ht : j ∈ S
  · simp [hi, ht]
  · have hz : v j = 0 := by simpa [hi, ht] using hj
    exact False.elim ((ne_of_lt (hneg j hi)) hz)
  · have hz : 0 = v j := by simpa [hi, ht] using hj
    exact False.elim ((ne_of_gt (hpos j (hS j ht) hi)) hz.symm)
  · simp [hi, ht]

/-- A positive-root subset with zero sum is empty. -/
theorem rootSubsetSum_eq_zero_iff [P.IsRootSystem] (S : Finset ι)
    (hS : ∀ j ∈ S, B.IsPos j) : rootSubsetSum P S = 0 ↔ S = ∅ := by
  constructor
  · intro hs
    have h := rootSubsetSum_inversions_unique P B 1 S hS
      (by simpa [rootSubsetSum] using hs)
    simpa using h
  · rintro rfl
    simp [rootSubsetSum]

/-- Humphreys' subset convention is the inversion set of the inverse element. -/
theorem rootSubsetSum_inverse_inversions_unique [P.IsRootSystem]
    (w : W) (S : Finset ι) (hS : ∀ j ∈ S, B.IsPos j)
    (heq : rootSubsetSum P S = rootSubsetSum P (inversions P B w⁻¹)) :
    S = inversions P B w⁻¹ :=
  rootSubsetSum_inversions_unique P B w⁻¹ S hS heq

end BGG.RootWords
