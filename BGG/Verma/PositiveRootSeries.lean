import BGG.Verma.PartitionDenominator

/-! The one-root geometric series and the product form of the Kostant function (§2.3 A). -/
noncomputable section
namespace BGG.Verma.PositiveRootSeries

open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "Φ" => rootSystem H
local notation "Wt" => H →ₗ[K] K
local notation "Pos" => {a : H.root // Δ.IsPos a}
local notation "X" => FormalCharacter (K := K) (fun i : Δ.support => RootPairing.root (rootSystem H) i)
local instance rootSeriesRing : CommRing X := characterRing H Δ

/-- Coefficient function of the ray in the negative root direction. -/
def ray (β μ : Wt) : ℤ := if ∃ n : ℕ, μ = n • (-β) then 1 else 0

/-- The ray in a positive root lies below zero in the simple-root order. -/
theorem ray_bounded (a : Pos) :
    BoundedSupport (K := K) (fun i : Δ.support => (Φ).root i) (ray H ((Φ).root a.val)) := by
  refine ⟨{0},?_⟩
  intro μ hμ
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, μ = n • (-(Φ).root a.val) := by
    by_contra hn
    exact hμ (ite_eq_right hn)
  obtain ⟨c,hc⟩ := positive_root_combination H Δ a.val a.property
  refine ⟨0,Finset.mem_singleton_self _,n • c,?_⟩
  rw [map_nsmul,← hc,smul_neg,zero_sub,neg_neg]

/-- The formal geometric series supported on the negative multiples of one positive root. -/
def factor (a : Pos) : X := ⟨ray H ((Φ).root a.val),ray_bounded H Δ a⟩

/-- Subtracting the translate by one negative root leaves only the coefficient at zero. -/
theorem ray_sub (β : Wt) (hβ : β ≠ 0) (μ : Wt) :
    ray H β μ - ray H β (μ - -β) = weightDelta 0 μ := by
  by_cases h : μ = 0
  · subst μ
    have hnot : ¬ ∃ n : ℕ, (0 : Wt) - -β = n • (-β) := by
      rintro ⟨n,hn⟩
      have hzero : (n+1) • (-β) = 0 := by rw [succ_nsmul,← hn,sub_add_cancel]
      rw [← Nat.cast_smul_eq_nsmul K] at hzero
      exact (smul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (neg_ne_zero.mpr hβ)) hzero
    rw [ray,ray,ite_eq_left ⟨0,(zero_smul ℕ (-β)).symm⟩,ite_eq_right hnot,sub_zero,weightDelta_self]
  · have he : (∃ n : ℕ, μ = n • (-β)) ↔ ∃ n : ℕ, μ - -β = n • (-β) := by
      constructor
      · rintro ⟨_|n,hn⟩
        · exact (h (hn.trans (zero_smul ℕ _))).elim
        · exact ⟨n,by rw [hn,succ_nsmul,add_sub_cancel_right]⟩
      · rintro ⟨n,hn⟩
        exact ⟨n+1,by rw [succ_nsmul,← hn,sub_add_cancel]⟩
    simp only [ray,he,sub_self,weightDelta,ite_eq_right h]

/-- Each one-root series is the convolution inverse of its denominator factor. -/
theorem factor_cancel (a : Pos) :
    (1 - FormalCharacter.exponential (-(Φ).root a.val)) * factor H Δ a = 1 := by
  rw [sub_mul,one_mul]
  apply Subtype.ext
  funext μ
  change ray H ((Φ).root a.val) μ -
    (FormalCharacter.exponential (-(Φ).root a.val) * factor H Δ a).val μ = weightDelta 0 μ
  rw [FormalCharacter.exponential_mul_apply]
  exact ray_sub H _ ((Φ).ne_zero a.val) μ

/-- The product of all one-root series is the PBW partition character. -/
theorem partition_eq_product :
    partitionElement H Δ = ∏ a : Pos, factor H Δ a := by
  have he : PartitionDenominator.denominator H Δ * (∏ a : Pos, factor H Δ a) = 1 := by
    rw [PartitionDenominator.denominator,← Finset.prod_mul_distrib]
    simp only [factor_cancel,Finset.prod_const_one]
  calc
    _ = partitionElement H Δ * (PartitionDenominator.denominator H Δ * ∏ a : Pos, factor H Δ a) := by
      rw [he,mul_one]
    _ = _ := by rw [← mul_assoc,PartitionDenominator.partition_mul_denominator,one_mul]

end BGG.Verma.PositiveRootSeries
