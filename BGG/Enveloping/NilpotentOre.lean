import BGG.Enveloping.Action
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NoncommRing

/-! Local nilpotence of inner adjoints and Ore divisibility in nilpotent enveloping algebras. -/
noncomputable section
namespace BGG.Enveloping
open Finset
attribute [local instance 100] LieRing.ofAssociativeRing

section Associative
variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- Once a power of a linear operator kills a vector, every higher power does too. -/
theorem end_pow_apply_eq_zero_of_le (D : Module.End K A) {u : A} {k m : ℕ}
    (hk : (D ^ k) u = 0) (hkm : k ≤ m) : (D ^ m) u = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [Nat.add_comm k r, pow_add, Module.End.mul_apply, hk, map_zero]

/-- The inner adjoint satisfies the associative product rule. -/
theorem inner_ad_mul (x a b : A) :
    LieAlgebra.ad K A x (a * b) =
      LieAlgebra.ad K A x a * b + a * LieAlgebra.ad K A x b := by
  simp only [LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket]
  noncomm_ring

/-- The iterated associative product rule, with binomial coefficients. -/
theorem inner_ad_pow_mul (x a b : A) (n : ℕ) :
    (LieAlgebra.ad K A x ^ n) (a * b) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 •
        ((LieAlgebra.ad K A x ^ ij.1) a * (LieAlgebra.ad K A x ^ ij.2) b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul
      (fun i j => (LieAlgebra.ad K A x ^ i) a * (LieAlgebra.ad K A x ^ j) b) n]
    simp only [pow_succ', Module.End.mul_apply, ih, map_sum, map_nsmul,
      inner_ad_mul, nsmul_add, sum_add_distrib]
    rw [add_comm, add_left_cancel_iff]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm]

/-- Left multiplication expands as the sum of right multiplication and the inner adjoint. -/
theorem pow_mul_eq_sum_inner_ad (x u : A) (n : ℕ) :
    x ^ n * u = ∑ ij ∈ antidiagonal n, n.choose ij.1 •
      ((LieAlgebra.ad K A x ^ ij.2) u * x ^ ij.1) := by
  have hd : LieAlgebra.ad K A x = LinearMap.mulLeft K x - LinearMap.mulRight K x :=
    congrFun (LieAlgebra.ad_eq_lmul_left_sub_lmul_right A) x
  have hc : Commute (LinearMap.mulRight K x) (LieAlgebra.ad K A x) := by
    rw [hd]
    exact (LinearMap.commute_mulLeft_right (R := K) x x).symm.sub_right (Commute.refl _)
  have he := LinearMap.congr_fun (hc.add_pow' n) u
  have hs : LinearMap.mulRight K x + LieAlgebra.ad K A x = LinearMap.mulLeft K x := by
    rw [hd]
    abel
  rw [hs] at he
  simpa only [LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.sum_apply,
    LinearMap.smul_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply] using he

/-- Local nilpotence of an inner adjoint is preserved under multiplication. -/
theorem inner_ad_locally_nilpotent_mul (x a b : A)
    (ha : ∃ p : ℕ, (LieAlgebra.ad K A x ^ p) a = 0)
    (hb : ∃ q : ℕ, (LieAlgebra.ad K A x ^ q) b = 0) :
    ∃ k : ℕ, (LieAlgebra.ad K A x ^ k) (a * b) = 0 := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  refine ⟨p + q, ?_⟩
  rw [inner_ad_pow_mul]
  apply sum_eq_zero
  intro ij hij
  have hs := mem_antidiagonal.mp hij
  by_cases hi : p ≤ ij.1
  · rw [end_pow_apply_eq_zero_of_le _ hp hi, zero_mul, nsmul_zero]
  · have hj : q ≤ ij.2 := by omega
    rw [end_pow_apply_eq_zero_of_le _ hq hj, mul_zero, nsmul_zero]

/-- Local nilpotence of a linear operator is preserved under addition of vectors. -/
theorem end_locally_nilpotent_add (D : Module.End K A) (a b : A)
    (ha : ∃ p : ℕ, (D ^ p) a = 0) (hb : ∃ q : ℕ, (D ^ q) b = 0) :
    ∃ k : ℕ, (D ^ k) (a + b) = 0 := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  refine ⟨p + q, ?_⟩
  rw [map_add, end_pow_apply_eq_zero_of_le _ hp (Nat.le_add_right p q),
    end_pow_apply_eq_zero_of_le _ hq (Nat.le_add_left q p), add_zero]

/-- The binomial expansion gives Ore divisibility whenever the inner adjoint kills u locally. -/
theorem pow_mul_right_divisible_of_inner_ad (x u : A) (k n : ℕ)
    (hk : (LieAlgebra.ad K A x ^ k) u = 0) :
    ∃ v : A, x ^ (k + n) * u = v * x ^ n := by
  let P : Submodule A A := Submodule.span A {x ^ n}
  have hm : x ^ (k + n) * u ∈ P := by
    rw [pow_mul_eq_sum_inner_ad (K := K)]
    apply Submodule.sum_mem
    intro ij hij
    have hs := mem_antidiagonal.mp hij
    by_cases hj : k ≤ ij.2
    · rw [end_pow_apply_eq_zero_of_le _ hk hj, zero_mul, nsmul_zero]
      exact P.zero_mem
    · have hi : n ≤ ij.1 := by omega
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hi
      have hterm : (LieAlgebra.ad K A x ^ ij.2) u * x ^ ij.1 ∈ P := by
        rw [hr, Nat.add_comm n r, pow_add, ← mul_assoc]
        exact P.smul_mem _ (Submodule.mem_span_singleton_self (x ^ n))
      exact P.toAddSubmonoid.nsmul_mem hterm _
  obtain ⟨v,hv⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨v,hv.symm⟩

end Associative

section NilpotentLie
variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
local notation "U" => UniversalEnvelopingAlgebra K L

/-- The canonical Lie map intertwines every power of the adjoint actions. -/
theorem inner_ad_pow_iota (x y : L) (n : ℕ) :
    (LieAlgebra.ad K U (UniversalEnvelopingAlgebra.ι K x) ^ n)
      (UniversalEnvelopingAlgebra.ι K y) =
      UniversalEnvelopingAlgebra.ι K ((LieAlgebra.ad K L x ^ n) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    exact ((UniversalEnvelopingAlgebra.ι K).map_lie x _).symm

variable [LieRing.IsNilpotent L]

/-- For a nilpotent Lie algebra, each inner adjoint by a Lie generator is locally nilpotent
on its actual universal enveloping algebra. No finite-dimensionality is needed. -/
theorem inner_ad_iota_locally_nilpotent (x : L) (u : U) :
    ∃ k : ℕ, (LieAlgebra.ad K U (UniversalEnvelopingAlgebra.ι K x) ^ k) u = 0 := by
  obtain ⟨k,hk⟩ := LieAlgebra.nilpotent_ad_of_nilpotent_algebra K L
  apply BGG.enveloping_induction (C := fun u =>
    ∃ k : ℕ, (LieAlgebra.ad K U (UniversalEnvelopingAlgebra.ι K x) ^ k) u = 0)
    ?_ ?_ ?_ ?_ u
  · intro r
    refine ⟨1, ?_⟩
    simp only [pow_one, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket]
    exact sub_eq_zero.mpr (Algebra.commutes r (UniversalEnvelopingAlgebra.ι K x)).symm
  · intro y
    refine ⟨k, ?_⟩
    rw [inner_ad_pow_iota, hk x, LinearMap.zero_apply, map_zero]
  · intro a b ha hb
    exact inner_ad_locally_nilpotent_mul _ a b ha hb
  · intro a b ha hb
    exact end_locally_nilpotent_add _ a b ha hb

/-- Humphreys 4.5: powers of a Lie generator satisfy the required right-divisibility relation.
The statement holds for every natural n, including zero, over any commutative base ring. -/
theorem nilpotent_ore (x : L) (u : U) (n : ℕ) :
    ∃ t : ℕ, n ≤ t ∧ ∃ v : U,
      (UniversalEnvelopingAlgebra.ι K x) ^ t * u = v * (UniversalEnvelopingAlgebra.ι K x) ^ n := by
  obtain ⟨k,hk⟩ := inner_ad_iota_locally_nilpotent x u
  refine ⟨k + n, Nat.le_add_left n k, ?_⟩
  exact pow_mul_right_divisible_of_inner_ad _ u k n hk

end NilpotentLie
end BGG.Enveloping

