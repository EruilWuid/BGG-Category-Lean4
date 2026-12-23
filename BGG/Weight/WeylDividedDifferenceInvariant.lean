import BGG.Weight.WeylDividedDifferenceReduced
import BGG.Weight.WeylLongestComplement

/-! Invariant coefficients, degree bounds and the actual longest divided difference. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight WeylDimensionAlternant

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "n₀" => weylLength H Δ w₀
local notation "∂[" i "]" => dividedDifference H Δ i
local notation "D" => weylDividedDifference H Δ
local notation "ℓ" => weylLength H Δ
local notation "s" => weylSimple H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

/-- The unshifted Weyl invariant algebra, expressed using the actual simple generators. -/
def ordinaryInvariants : Subalgebra K A where
  carrier := {p | ∀ i : Δ.support, reflect H Δ i p = p}
  mul_mem' {a b} ha hb i := by rw [map_mul,ha i,hb i]
  add_mem' {a b} ha hb i := by rw [map_add,ha i,hb i]
  zero_mem' i := map_zero _
  one_mem' i := map_one _
  algebraMap_mem' r i := (reflect H Δ i).commutes r

theorem mem_ordinaryInvariants (p : A) : p ∈ ordinaryInvariants H Δ ↔ ∀ i : Δ.support, reflect H Δ i p = p :=
  Iff.rfl

/-- The opposite reflection changes the sign of the simple divided difference. -/
theorem dividedDifference_reflect (i : Δ.support) (p : A) : ∂[i] (reflect H Δ i p) = -∂[i] p := by
  apply mul_left_cancel₀ (line_ne_zero H Δ i)
  rw [line_mul_dividedDifference,reflect_involutive,mul_neg,line_mul_dividedDifference]
  abel

/-- Every simple divided difference is linear over the common invariant algebra. -/
theorem dividedDifference_mul_invariant (i : Δ.support) (p q : A) (hp : p ∈ ordinaryInvariants H Δ) :
    ∂[i] (p*q) = p*∂[i] q := by
  have hf := (mem_ordinaryInvariants H Δ p).mp hp i
  rw [dividedDifference_mul, (dividedDifference_eq_zero_iff H Δ i p).mpr hf,zero_mul,zero_add,hf]

theorem dividedDifferenceWord_mul_invariant (a : List Δ.support) (p q : A) (hp : p ∈ ordinaryInvariants H Δ) :
    dividedDifferenceWord H Δ a (p*q) = p*dividedDifferenceWord H Δ a q := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [dividedDifferenceWord_cons,dividedDifferenceWord_cons,ih,dividedDifference_mul_invariant H Δ i p _ hp]

theorem weylDividedDifference_mul_invariant (w : W) (p q : A) (hp : p ∈ ordinaryInvariants H Δ) :
    D w (p*q) = p*D w q := dividedDifferenceWord_mul_invariant H Δ _ p q hp

/-- A simple reflection preserves the polynomial degree bound. -/
theorem reflect_totalDegree_le (i : Δ.support) (p : A) : (reflect H Δ i p).totalDegree ≤ p.totalDegree := by
  calc
    _ = (reflect H Δ i (∑ d ∈ Finset.range (p.totalDegree+1), homogeneousComponent d p)).totalDegree :=
      congrArg (fun q : A => (reflect H Δ i q).totalDegree) (sum_homogeneousComponent p).symm
    _ ≤ _ := by
      rw [map_sum]
      apply totalDegree_finsetSum_le
      intro d hd
      have hb : d ≤ p.totalDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
      have hhom : (reflect H Δ i (homogeneousComponent d p)).IsHomogeneous d :=
        ordinaryPolynomialAction_homogeneous H Δ (toSimple H Δ (s i))
          (homogeneousComponent_isHomogeneous d p)
      exact hhom.totalDegree_le.trans hb

/-- The simple coroot line is a nonzero homogeneous polynomial of degree one. -/
theorem line_totalDegree (i : Δ.support) : (line H Δ i).totalDegree = 1 :=
  (basisLinearPolynomial_homogeneous (cartanBasis H Δ) ((rootSystem H).coroot i)).totalDegree
    (line_ne_zero H Δ i)

/-- A simple divided difference lowers the total degree bound by one. -/
theorem dividedDifference_totalDegree_le (i : Δ.support) (p : A) : (∂[i] p).totalDegree ≤ p.totalDegree-1 := by
  by_cases hz : ∂[i] p = 0
  · simp [hz]
  have he : 1 + (∂[i] p).totalDegree = (p - reflect H Δ i p).totalDegree := by
    rw [← line_mul_dividedDifference H Δ i p,
      totalDegree_mul_of_isDomain (line_ne_zero H Δ i) hz,line_totalDegree]
  have hle : (p - reflect H Δ i p).totalDegree ≤ p.totalDegree := by
    rw [sub_eq_add_neg]
    apply (totalDegree_add _ _).trans
    rw [totalDegree_neg]
    exact max_le le_rfl (reflect_totalDegree_le H Δ i p)
  omega

theorem dividedDifferenceWord_totalDegree_le (a : List Δ.support) (p : A) :
    (dividedDifferenceWord H Δ a p).totalDegree ≤ p.totalDegree-a.length := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [dividedDifferenceWord_cons,List.length_cons]
    have ht := dividedDifference_totalDegree_le H Δ i (dividedDifferenceWord H Δ a p)
    omega

theorem weylDividedDifference_totalDegree_le (w : W) (p : A) : (D w p).totalDegree ≤ p.totalDegree-ℓ w := by
  obtain ⟨a,ha,rfl⟩ := exists_weylReduced H Δ w
  rw [weylDividedDifference_eq_word H Δ a ha,show ℓ (weylWord H Δ a) = a.length from ha]
  exact dividedDifferenceWord_totalDegree_le H Δ a p

theorem weylDividedDifference_simple (i : Δ.support) : D (s i) = ∂[i] := by
  have hr : WeylReduced H Δ [i] := by simp [WeylReduced,weylWord_cons]
  simpa only [weylWord_cons,weylWord_nil,mul_one,dividedDifferenceWord,LinearMap.comp_id] using
    weylDividedDifference_eq_word H Δ [i] hr

/-- The longest operator takes values in the ordinary invariant algebra. -/
theorem longest_dividedDifference_mem_invariants (p : A) : D w₀ p ∈ ordinaryInvariants H Δ := by
  apply (mem_ordinaryInvariants H Δ _).mpr
  intro i
  apply (dividedDifference_eq_zero_iff H Δ i _).mp
  have h := weylDividedDifference_comp H Δ (s i) w₀
  have hn : ℓ (s i*w₀) ≠ ℓ (s i)+n₀ := by
    rw [weylLength_mul_longest,weylLength_simple]
    omega
  rw [weylDividedDifference_simple,if_neg hn] at h
  exact LinearMap.congr_fun h p

/-- A simple reflection on the input negates the longest divided difference. -/
theorem longest_dividedDifference_reflect (p : A) (i : Δ.support) :
    D w₀ (reflect H Δ i p) = -D w₀ p := by
  have hm : 1 ≤ n₀ := by
    rcases weylLength_mul_simple H Δ w₀ i with h | h
    · rw [weylLength_longest_mul,weylLength_simple] at h
      omega
    · omega
  have he : ℓ ((w₀*s i)*s i) = ℓ (w₀*s i)+ℓ (s i) := by
    rw [mul_assoc,weylSimple_mul_self,mul_one,weylLength_longest_mul,weylLength_simple]
    omega
  have h := weylDividedDifference_comp H Δ (w₀*s i) (s i)
  rw [if_pos he,mul_assoc,weylSimple_mul_self,mul_one,weylDividedDifference_simple] at h
  rw [← h,LinearMap.comp_apply,LinearMap.comp_apply,dividedDifference_reflect,map_neg]

end BGG.Center.WeylReflectionPolynomial
