import BGG.Examples.TypeB2.Roots

/-! In type B₂, half the short simple root has just the four short roots as integral roots. -/
set_option Elab.async false
noncomputable section
namespace BGG.Examples.TypeB2
open Module LieAlgebra.IsKilling BGG.Weight
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local notation "Φ" => rootSystem H
local notation "s" => RootPairing.reflectionPerm (Φ)
local notation "r" => RootPairing.root (Φ)
local notation "c" => RootPairing.coroot (Φ)
variable {α β : H.root}

def half (α : H.root) : Wt := (2 : K)⁻¹ • r α

theorem neg_integral_iff (ξ : Wt) (a : H.root) :
    IntegralRoot H ξ (opposite H a) ↔ IntegralRoot H ξ a := by
  unfold IntegralRoot
  rw [opposite_coroot,map_neg]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨-n,by rw [Int.cast_neg,← h,neg_neg]⟩
  · rintro ⟨n,h⟩
    exact ⟨-n,by rw [Int.cast_neg,← h]⟩

theorem not_half_integer {F : Type*} [Field F] [CharZero F] {x : F} (hx : x+x = 1)
    (n : ℤ) : x ≠ (n : F) := by
  intro he
  rw [he] at hx
  have hn : n + n = 1 := by exact_mod_cast hx
  omega

theorem half_integral_self (α : H.root) : IntegralRoot H (half H α) α := by
  have he : r α (c α) = 2 := (Φ).root_coroot_two α
  refine ⟨1,?_⟩
  rw [half,LinearMap.smul_apply,smul_eq_mul,he,Int.cast_one,inv_mul_cancel₀ (by norm_num : (2:K) ≠ 0)]

variable (h : IsB2 H Δ α β)
include h

theorem IsB2.short_sum_integral : IntegralRoot H (half H α) (s β α) := by
  have ha : r α (c α) = 2 := (Φ).root_coroot_two α
  have hb : r α (c β) = -1 := h.short_long
  refine ⟨0,?_⟩
  rw [half,LinearMap.smul_apply,smul_eq_mul,h.short_sum_coroot H Δ,map_add,map_smul,
    smul_eq_mul,ha,hb,Int.cast_zero]
  ring

theorem IsB2.long_not_integral : ¬ IntegralRoot H (half H α) β := by
  have hb : r α (c β) = -1 := h.short_long
  rintro ⟨n,hn⟩
  exact not_half_integer (x := -(half H α (c β))) (by
    rw [half,LinearMap.smul_apply,smul_eq_mul,hb]
    ring) (-n) (by rw [Int.cast_neg,hn])

theorem IsB2.highest_not_integral : ¬ IntegralRoot H (half H α) (s α β) := by
  have ha : r α (c α) = 2 := (Φ).root_coroot_two α
  have hb : r α (c β) = -1 := h.short_long
  rintro ⟨n,hn⟩
  exact not_half_integer (x := half H α (c (s α β))) (by
    rw [half,LinearMap.smul_apply,smul_eq_mul,h.highest_coroot H Δ,map_add,ha,hb]
    ring) n hn

theorem IsB2.integral_iff_short (a : H.root) :
    IntegralRoot H (half H α) a ↔ Along H a α ∨ Along H a (s β α) := by
  constructor
  · intro ha
    rcases h.exhaustive H Δ a with h'|h'|h'|h'
    · exact .inl h'
    · exact .inr h'
    · rcases h' with he|he <;> rw [he] at ha
      · exact (h.long_not_integral H Δ ha).elim
      · exact (h.long_not_integral H Δ ((neg_integral_iff H _ _).mp ha)).elim
    · rcases h' with he|he <;> rw [he] at ha
      · exact (h.highest_not_integral H Δ ha).elim
      · exact (h.highest_not_integral H Δ ((neg_integral_iff H _ _).mp ha)).elim
  · rintro (ha|ha) <;> rcases ha with he|he <;> rw [he]
    · exact half_integral_self H _
    · exact (neg_integral_iff H _ _).mpr (half_integral_self H _)
    · exact h.short_sum_integral H Δ
    · exact (neg_integral_iff H _ _).mpr (h.short_sum_integral H Δ)

theorem IsB2.integral_roots (a : H.root) :
    IntegralRoot H (half H α) a ↔
    r a = r α ∨ r a = -(r α) ∨ r a = r α + r β ∨ r a = -(r α + r β) := by
  rw [h.integral_iff_short H Δ,← h.short_sum H Δ,← opposite_root H,← opposite_root H]
  simp only [Along,(Φ).root.injective.eq_iff,or_assoc]

end BGG.Examples.TypeB2
