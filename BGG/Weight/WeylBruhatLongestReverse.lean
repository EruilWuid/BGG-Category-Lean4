import BGG.Weight.WeylLongestComplement
import BGG.Weight.DotBruhat

noncomputable section
namespace BGG.Weight
open Module LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "t" => RootWords.longest (rootSystem H) Δ
local notation "ℓ" => weylLength H Δ

theorem single_of_gap_one {u v : (rootSystem H).weylGroup} (h : WeylBruhatLE H Δ u v)
    (hg : ℓ v = ℓ u + 1) : WeylBruhatStep H Δ u v := by
  cases h with
  | refl => omega
  | @tail x y hx hs =>
    rcases weylBruhatLE_eq_or_length_lt H Δ hx with rfl | hl
    · exact hs
    · obtain ⟨_, _, _, hxy⟩ := hs
      omega

theorem reverse_longest_step {u v : (rootSystem H).weylGroup} (h : WeylBruhatStep H Δ u v) :
    WeylBruhatStep H Δ (v*t) (u*t) := by
  obtain ⟨i,hi,rfl,hl⟩ := h
  let r := RootPairing.weylGroup.ofIdx (rootSystem H) i
  let γ := (rootSystem H).weylGroupToPerm u i
  have hp : Δ.IsPos γ := by
    by_contra hn
    exact (Nat.lt_asymm hl) (weylLength_mul_reflection_lt_of_not_isPos H Δ u i hi hn)
  have he : RootPairing.weylGroup.ofIdx (rootSystem H) γ * ((u*r)*t) = u*t := by
    rw [weyl_reflection_conjugate H u i]
    have hr : r*r = 1 := weylReflection_mul_self H i
    change (u*r*u⁻¹) * (u*r*t) = u*t
    calc
      _ = u*(r*r)*t := by group
      _ = _ := by rw [hr, mul_one]
  have hb : ℓ (u*r) ≤ ℓ t := by
    simp only [weylLength_eq_rootWords_length]
    exact RootWords.length_longest _ Δ _
  have ht : ℓ ((u*r)*t) < ℓ (u*t) := by
    rw [weylLength_mul_longest, weylLength_mul_longest]
    change ℓ u < ℓ (u*r) at hl
    omega
  have hs := weylBruhatStep_reflection_mul H Δ ((u*r)*t) γ hp (by rwa [he])
  rwa [he] at hs

theorem reverse_longest_le {u v : (rootSystem H).weylGroup} (h : WeylBruhatLE H Δ u v) :
    WeylBruhatLE H Δ (v*t) (u*t) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact (Relation.ReflTransGen.single (reverse_longest_step H Δ hs)).trans ih

theorem reverse_longest_iff (u v : (rootSystem H).weylGroup) :
    WeylBruhatLE H Δ (v*t) (u*t) ↔ WeylBruhatLE H Δ u v := by
  have htt : t*t = 1 := by simpa only [RootWords.longest_inv] using inv_mul_cancel t
  exact ⟨fun h => by simpa only [mul_assoc, htt, mul_one] using reverse_longest_le H Δ h,
    reverse_longest_le H Δ⟩

theorem reverse_longest_cover {u v : (rootSystem H).weylGroup} (h : WeylBruhatLE H Δ u v)
    (hg : ℓ v = ℓ u+1) : WeylBruhatStep H Δ (v*t) (u*t) ∧ ℓ (u*t) = ℓ (v*t)+1 := by
  refine ⟨reverse_longest_step H Δ (single_of_gap_one H Δ h hg), ?_⟩
  have hb : ℓ v ≤ ℓ t := by
    simp only [weylLength_eq_rootWords_length]
    exact RootWords.length_longest _ Δ _
  rw [weylLength_mul_longest, weylLength_mul_longest]
  omega

end BGG.Weight
