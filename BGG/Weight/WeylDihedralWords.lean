import BGG.Weight.WeylInversions
import Mathlib.GroupTheory.OrderOfElement

noncomputable section
namespace BGG.WeylDihedralWords
open Module LieAlgebra.IsKilling BGG.Weight
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

theorem word_parity (a : List Δ.support) :
    weylLength H Δ (weylWord H Δ a) % 2 = a.length % 2 := by
  induction a with
  | nil => simp
  | cons i a ih =>
    have h := weylLength_simple_mul H Δ (weylWord H Δ a) i
    rw [weylWord_cons,List.length_cons]
    omega

theorem rotation_even (i j : Δ.support) (n : ℕ) :
    weylLength H Δ ((weylSimple H Δ i * weylSimple H Δ j)^n) % 2 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let w := (weylSimple H Δ i * weylSimple H Δ j)^n
    have h₁ := weylLength_simple_mul H Δ w j
    have h₂ := weylLength_simple_mul H Δ (weylSimple H Δ j*w) i
    rw [pow_succ', mul_assoc]
    change weylLength H Δ w % 2 = 0 at ih
    change weylLength H Δ (weylSimple H Δ i*(weylSimple H Δ j*w)) % 2 = 0
    omega

theorem rotation_ne_reflection (i j : Δ.support) (k l : ℕ) :
    (weylSimple H Δ i * weylSimple H Δ j)^k ≠
      weylSimple H Δ j * (weylSimple H Δ i * weylSimple H Δ j)^l := by
  intro he
  have hk := rotation_even H Δ i j k
  have hl := rotation_even H Δ i j l
  have hs := weylLength_simple_mul H Δ ((weylSimple H Δ i * weylSimple H Δ j)^l) j
  rw [he] at hk
  omega

def normal (i j : Δ.support) (odd : Bool) (k : ℕ) : (rootSystem H).weylGroup :=
  (if odd then weylSimple H Δ j else 1) * (weylSimple H Δ i * weylSimple H Δ j)^k

theorem normal_injective (i j : Δ.support) :
    Function.Injective (fun a : Bool × Fin (orderOf (weylSimple H Δ i * weylSimple H Δ j)) =>
      normal H Δ i j a.1 a.2.val) := by
  rintro ⟨f,k⟩ ⟨g,l⟩ h
  have hp {x y : Fin (orderOf (weylSimple H Δ i * weylSimple H Δ j))}
      (he : (weylSimple H Δ i * weylSimple H Δ j)^x.val = (weylSimple H Δ i * weylSimple H Δ j)^y.val) :
      x = y := Fin.ext (pow_injOn_Iio_orderOf x.isLt y.isLt he)
  cases f <;> cases g <;> simp only [normal,Bool.false_eq_true,if_false,one_mul,if_true] at h
  · exact congrArg (fun a => (false,a)) (hp h)
  · exact (rotation_ne_reflection H Δ i j k l h).elim
  · exact (rotation_ne_reflection H Δ i j l k h.symm).elim
  · exact congrArg (fun a => (true,a)) (hp (mul_left_cancel h))

theorem opposite_even_ne {G : Type*} [Group G] (a b : G) (ha : a⁻¹ = a) (hb : b⁻¹ = b)
    {k l : ℕ} (hl : l < k) (hm : 2*k ≤ orderOf (a*b)) :
    (a*b)^k ≠ (b*a)^l := by
  intro he
  have hi : b*a = (a*b)⁻¹ := by rw [mul_inv_rev, ha, hb]
  have hz : (a*b)^(k+l) = 1 := by rw [pow_add,he,hi,inv_pow,inv_mul_cancel]
  have hbound := orderOf_le_of_pow_eq_one (show 0 < k+l by omega) hz
  omega

theorem opposite_odd_ne {G : Type*} [Group G] (a b : G) (ha : a⁻¹ = a) (hb : b⁻¹ = b)
    {k l : ℕ} (hl : l < k) (hm : 2*k+1 ≤ orderOf (a*b)) :
    b*(a*b)^k ≠ a*(b*a)^l := by
  intro he
  have hi : b*a = (a*b)⁻¹ := by rw [mul_inv_rev,ha,hb]
  have hbb : b*b = 1 := by simpa only [hb] using inv_mul_cancel b
  have h := congrArg (fun z => b*z) he
  change b*(b*(a*b)^k) = b*(a*(b*a)^l) at h
  rw [← mul_assoc, hbb, one_mul, ← mul_assoc, ← pow_succ', hi, inv_pow] at h
  have hz : (a*b)^(k+(l+1)) = 1 := by rw [pow_add,h,inv_mul_cancel]
  have hbound := orderOf_le_of_pow_eq_one (show 0 < k+(l+1) by omega) hz
  omega

end BGG.WeylDihedralWords
