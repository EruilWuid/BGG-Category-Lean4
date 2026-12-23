import BGG.Examples.Sl2.Model
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace BGG.Sl2.Verma

def shift (m : ℕ) : Space →ₗ[ℂ] Space :=
  Finsupp.linearCombination ℂ (fun n => v (n + (m + 1)))

@[simp] lemma shift_v (m n : ℕ) : shift m (v n) = v (n + (m + 1)) := by
  simp [shift, v]

lemma shift_lower (m : ℕ) : shift m * lower = lower * shift m := by
  apply ext_basis
  intro n
  simp [Module.End.mul_apply, Nat.add_comm, Nat.add_left_comm]

lemma shift_cartan (m : ℕ) :
    shift m * cartan (-(m : ℂ) - 2) = cartan (m : ℂ) * shift m := by
  apply ext_basis
  intro n
  simp only [Module.End.mul_apply, cartan_v, map_smul, shift_v, Nat.cast_add, Nat.cast_one]
  module

lemma shift_raise (m : ℕ) :
    shift m * raise (-(m : ℂ) - 2) = raise (m : ℂ) * shift m := by
  apply ext_basis
  intro n
  cases n with
  | zero => simp [Module.End.mul_apply]
  | succ n =>
    simp only [Module.End.mul_apply, raise_v_succ, shift_v, map_smul]
    rw [show n + 1 + (m + 1) = (n + (m + 1)) + 1 by omega, raise_v_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    module

lemma shift_coeff (m : ℕ) (w : Space) (n : ℕ) :
    (shift m w) (n + (m + 1)) = w n := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single j c =>
    rw [← Finsupp.smul_single_one j c]
    change (shift m (c • v j)) _ = _
    rw [map_smul, shift_v]
    simp [v, Finsupp.single_apply]

lemma shift_injective (m : ℕ) : Function.Injective (shift m) := by
  intro a b hab
  ext n
  simpa only [shift_coeff] using congrArg (fun z : Space => z (n + (m + 1))) hab

lemma shift_coeff_low (m : ℕ) (w : Space) (n : ℕ) (hn : n ≤ m) :
    (shift m w) n = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single j c =>
    rw [← Finsupp.smul_single_one j c]
    change (shift m (c • v j)) n = _
    rw [map_smul, shift_v]
    have hj : j + (m + 1) ≠ n := by omega
    simp [v, Ne.symm hj]

lemma singular_vector (m : ℕ) : raise (m : ℂ) (v (m + 1)) = 0 := by simp

end BGG.Sl2.Verma



