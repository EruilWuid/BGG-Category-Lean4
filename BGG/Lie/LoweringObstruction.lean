import BGG.Lie.FiniteRepresentationSl2

/-! An sl2 string obstruction for a vector of weight -2. Only the
lowering string of the vector itself has to terminate. -/
set_option Elab.async false
noncomputable section
namespace BGG.FiniteRepresentationSl2
open LieModule
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  {h e f : L} (t : IsSl2Triple h e f)
local notation "F" => toEnd K L M f
include t
set_option maxHeartbeats 550000

theorem lie_e_pow_succ_of_fe_zero {v : M} (hv : ⁅f,⁅e,v⁆⁆ = 0) (n : ℕ) :
    ⁅e, (F ^ (n + 1)) v⁆ = ((n + 1 : ℕ) : K) •
      ((F ^ n) (⁅h, v⁆ - (n : K) • v)) := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, toEnd_apply_apply, pow_zero, Module.End.one_apply,
      Nat.cast_zero, Nat.cast_one, zero_smul, sub_zero, one_smul]
    rw [leibniz_lie, t.lie_e_f, hv, add_zero]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply, leibniz_lie, t.lie_e_f,
      lie_h_pow_f t v (n + 1), ih, lie_smul]
    simp only [map_sub, map_smul, lie_sub, lie_smul, Nat.cast_add, Nat.cast_one,
      pow_succ', Module.End.mul_apply, toEnd_apply_apply]
    module

theorem eq_zero_of_lowering_terminates {v : M} (hh : ⁅h,v⁆ = (-2 : K) • v)
    (hv : ⁅f,⁅e,v⁆⁆ = 0) (ht : ∃ n : ℕ, (F ^ n) v = 0) : v = 0 := by
  by_contra hn
  obtain ⟨n,hs,hz⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hn ht
  have he := lie_e_pow_succ_of_fe_zero (K:=K) t hv n
  rw [hz,lie_zero,hh,← sub_smul,map_smul,smul_smul] at he
  have hne : (-2 : K) - n ≠ 0 := by
    have h : (-2 : ℤ) - n ≠ 0 := by omega
    exact_mod_cast h
  exact (smul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hne) hs) he.symm

end BGG.FiniteRepresentationSl2
