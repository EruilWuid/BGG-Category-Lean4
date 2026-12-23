import BGG.Weight.LongestWeylRho
import BGG.Center.DominantShift
import BGG.Jantzen.DeformationNondegeneracy
import BGG.Verma.IntegralRootEmbedding

/-! Comparing two positive systems using the orbit of rho. -/
noncomputable section
namespace BGG.Weight.WeylBaseComparison
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight BGG.RootWords
open scoped Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ Γ : (rootSystem H).Base)
local notation "Φ" => rootSystem H
local notation "σ" => RootPairing.weylGroupToPerm (rootSystem H)
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "Wt" => H →ₗ[K] K
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "UH" => UniversalEnvelopingAlgebra K H
local notation "Z" => Subalgebra.center K (UniversalEnvelopingAlgebra K L)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [local instance] BGG.Weight.weylRootIndexNeg

/-- The two positive systems agree after pulling the second one back by w. -/
def Matches (w : W) : Prop := ∀ a : H.root, Γ.IsPos a ↔ Δ.IsPos (σ w⁻¹ a)

/-- Dominant integrality on the simple coroots implies a natural value on
every positive coroot. -/
theorem coroot_nat {μ : Wt} (hd : DominantIntegral H Δ μ)
    (a : H.root) (ha : Δ.IsPos a) : ∃ n : ℕ, μ ((Φ).coroot a) = (n : K) := by
  have hp := (isPos_iff_coroot_isPos H Δ a).mp ha
  have simple (j : Δ.support) : ∃ n : ℕ, μ ((Φ).coroot j) = (n : K) := by
    rw [show (Φ).coroot j = (generatorBasis H Δ).h' j from (Subtype.ext (generatorBasis_h H Δ j)).symm]
    exact hd j
  apply hp.induction_on_add
  · intro j hj
    exact simple ⟨j,hj⟩
  · intro i j k hk hi hj
    obtain ⟨m,hm⟩ := hi
    obtain ⟨n,hn⟩ := simple ⟨j,hj⟩
    change (Φ).coroot k = (Φ).coroot i + (Φ).coroot j at hk
    exact ⟨m+n,by rw [hk,map_add,hm,hn,Nat.cast_add]⟩

/-- A Weyl element moving the original rho into the second dominant chamber
matches the positive systems. -/
theorem matches_of_dominant (w : W) (hw : DominantIntegral H Γ (w • Center.rho H Δ)) :
    Matches H Δ Γ w := by
  have forward (a : H.root) (ha : Γ.IsPos a) : Δ.IsPos (σ w⁻¹ a) := by
    obtain ⟨n,hn⟩ := coroot_nat H Γ hw a ha
    have hval : (w • Center.rho H Δ) ((Φ).coroot a) =
        Center.rho H Δ ((Φ).coroot (σ w⁻¹ a)) := coroot_smul (Φ) w (Center.rho H Δ) a
    rw [hval] at hn
    by_contra hneg
    obtain ⟨m,hm,he⟩ := Jantzen.Deformation.rho_positive_coroot H Δ (-(σ w⁻¹ a))
      ((RootPairing.Base.IsPos.neg_iff_not Δ _).mpr hneg)
    let b := σ w⁻¹ a
    change Center.rho H Δ ((Φ).coroot ((Φ).reflectionPerm b b)) = (m : K) at he
    rw [RootPairing.coroot_reflectionPerm,RootPairing.coreflection_apply_self,map_neg,hn] at he
    have hc : -(n : ℤ) = (m : ℤ) := by exact_mod_cast he
    omega
  intro a
  refine ⟨forward a,?_⟩
  intro hp
  by_contra h
  have hn := forward (-a) ((RootPairing.Base.IsPos.neg_iff_not Γ _).mpr h)
  rw [weylRoot_neg,RootPairing.Base.IsPos.neg_iff_not] at hn
  exact hn hp

/-- For two bases of the actual root system there exists a matching Weyl element. -/
theorem exists_matches : ∃ w : W, Matches H Δ Γ w := by
  have hi : Center.IntegralWeight H Γ (Center.rho H Δ) := by
    intro i
    rw [← show (Φ).coroot i = (generatorBasis H Γ).h' i from
      (Subtype.ext (generatorBasis_h H Γ i)).symm]
    exact Verma.integralWeight_coroot H Δ _ (Center.integralWeight_of_dominantIntegral H Δ
      (Center.rho_dominantIntegral H Δ)) i
  obtain ⟨g,hg⟩ := Center.exists_dominantIntegral_in_weyl_orbit H Γ hi
  let w : W := ⟨g.val,Center.simpleReflectionGroup_le_weylGroup H Γ g.property⟩
  exact ⟨w,matches_of_dominant H Δ Γ w hg⟩

/-- The same element transports the two half sums. -/
theorem matches_rho {w : W} (hw : Matches H Δ Γ w) :
    w • Center.rho H Δ = Center.rho H Γ := by
  have he : (positiveRoots (Φ) Γ).image (σ w⁻¹) = positiveRoots (Φ) Δ := by
    ext a
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hw b).mp (Finset.mem_filter.mp hb).2⟩
    · intro ha
      obtain ⟨b,rfl⟩ := (σ w⁻¹).surjective a
      exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(hw b).mpr (Finset.mem_filter.mp ha).2⟩,rfl⟩
  have hs : w⁻¹ • (Center.rho H Γ + Center.rho H Γ) = Center.rho H Δ + Center.rho H Δ := by
    rw [← positiveRootSum_eq_rho_add,← positiveRootSum_eq_rho_add,rootSubsetSum,rootSubsetSum,
      ← he,Finset.sum_image (σ w⁻¹).injective.injOn,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun a _ => RootPairing.weylGroup_apply_root (Φ) w⁻¹ a)
  rw [smul_add,← two_smul K,← two_smul K] at hs
  have h := smul_right_injective (Wt) (two_ne_zero : (2:K) ≠ 0) hs
  rw [← h,smul_inv_smul]

/-- Pullback by the matching element preserves every integral root-order inequality. -/
theorem matches_order {w : W} (hw : Matches H Δ Γ w) {μ ν : Wt}
    (hle : WeightLE (k := K) (fun i : Γ.support => (Φ).root i) μ ν) :
    WeightLE (k := K) (fun i : Δ.support => (Φ).root i) (w⁻¹ • μ) (w⁻¹ • ν) := by
  obtain ⟨c,hc⟩ := hle
  unfold WeightLE
  rw [← smul_sub,hc]
  clear hc
  induction c using Finsupp.induction with
  | zero => exact ⟨0,by simp⟩
  | @single_add i n c _ _ ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨b,hb⟩ := Verma.positive_root_combination H Δ (σ w⁻¹ i)
      ((hw i).mp (Γ.isPos_of_mem_support i.property))
    refine ⟨n • b+d,?_⟩
    rw [map_add,positiveCombination_single,Nat.cast_smul_eq_nsmul,smul_add,
      smul_comm w⁻¹ n,RootPairing.weylGroup_apply_root,hb,hd,map_add,map_nsmul]

end BGG.Weight.WeylBaseComparison
