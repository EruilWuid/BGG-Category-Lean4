import BGG.Weight.WeylBruhatLifting
import BGG.Weight.WeylBruhatThinness

/-! A saturated last step in every nontrivial Weyl Bruhat interval. -/
set_option Elab.async false
noncomputable section
namespace BGG.Weight
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "ℓ" => weylLength H Δ
local notation "S" => weylSimple H Δ

theorem bruhat_predecessor {x y : W} (h : WeylBruhatLE H Δ x y) (hlt : ℓ x < ℓ y) :
    ∃ z : W, WeylBruhatLE H Δ x z ∧ WeylBruhatLE H Δ z y ∧ ℓ z + 1 = ℓ y := by
  generalize hd : ℓ y = d
  induction d using Nat.strong_induction_on generalizing x y with
  | h d ih =>
    have hy : y ≠ 1 := by intro he; rw [he,weylLength_one] at hlt; omega
    obtain ⟨i,hi⟩ := exists_weylLength_left_descent H Δ y hy
    have hd' : ¬ ℓ y < ℓ (S i*y) := by omega
    have hsy : ℓ (S i*y)+1 = ℓ y := (weylLength_simple_mul H Δ y i).resolve_left (by omega)
    have hs : WeylBruhatLE H Δ (S i*y) y := simple_desc_le H Δ i y hd'
    by_cases ha : ℓ x < ℓ (S i*x)
    · exact ⟨S i*y,(lifting_mixed H Δ h i ha hd').1,hs,hsy.trans hd⟩
    have hsx : ℓ (S i*x)+1 = ℓ x := (weylLength_simple_mul H Δ x i).resolve_left (by omega)
    have hdown := lifting_both_desc H Δ h i ha hd'
    obtain ⟨z,hxz,hzy,hz⟩ := ih _ (by omega) hdown (by omega) rfl
    have hax : ℓ (S i*x) < ℓ (S i*(S i*x)) := by
      rw [← mul_assoc,weylSimple_mul_self,one_mul]; omega
    by_cases haz : ℓ z < ℓ (S i*z)
    · have hay : ℓ (S i*y) < ℓ (S i*(S i*y)) := by
        rw [← mul_assoc,weylSimple_mul_self,one_mul]; omega
      have hxz' := lifting_both_asc H Δ hxz i hax haz
      have hzy' := lifting_both_asc H Δ hzy i haz hay
      rw [← mul_assoc,weylSimple_mul_self,one_mul] at hxz' hzy'
      have hsz := weylLength_simple_mul H Δ z i
      exact ⟨S i*z,hxz',hzy',by omega⟩
    · have hxz' := (lifting_mixed H Δ hxz i hax haz).2
      rw [← mul_assoc,weylSimple_mul_self,one_mul] at hxz'
      exact ⟨S i*y,weylBruhatLE_trans H Δ hxz' hzy,hs,hsy.trans hd⟩

end BGG.Weight
