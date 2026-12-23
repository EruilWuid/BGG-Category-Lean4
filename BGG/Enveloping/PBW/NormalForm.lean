import BGG.Enveloping.PBW.Ordered
import Mathlib.Data.List.Shortlex

/-! A terminating, deterministic choice of reduction for finite bases.
This constructs representatives; it does not yet prove independence of the choice of redex. -/
namespace BGG.PBW
open Module
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- Ordered words index the target free module of the normalization algorithm. -/
abbrev OrderedWord (n : ℕ) := {w : List (Fin n) // w.SortedLE}

/-- An adjacent inversion together with its surrounding context. -/
structure Redex (w : List (Fin n)) where
  pre : List (Fin n)
  post : List (Fin n)
  high : Fin n
  low : Fin n
  inversion : low < high
  eq_word : w = pre ++ high :: low :: post

theorem exists_redex (w : List (Fin n)) (h : ¬w.SortedLE) : Nonempty (Redex w) := by
  induction w with
  | nil => exact (h (List.sortedLE_iff_pairwise.mpr (by simp))).elim
  | cons a l ih =>
    cases l with
    | nil => exact (h (List.sortedLE_iff_pairwise.mpr (by simp))).elim
    | cons c l =>
      by_cases ht : (c :: l).SortedLE
      · have ha : c < a := by
          by_contra hn
          have hac : a ≤ c := le_of_not_gt hn
          apply h
          apply List.sortedLE_iff_pairwise.mpr
          exact List.pairwise_cons_cons_iff_of_trans.mpr ⟨hac, ht.pairwise⟩
        exact ⟨⟨[], l, a, c, ha, rfl⟩⟩
      · obtain ⟨r⟩ := ih ht
        exact ⟨⟨a :: r.pre, r.post, r.high, r.low, r.inversion,
          by simp only [List.cons_append, ← r.eq_word]⟩⟩

/-- The shortlex relation is well-founded because the basis has finite ordered index type. -/
theorem wordOrder_wf (n : ℕ) : WellFounded (List.Shortlex ((· < ·) : Fin n → Fin n → Prop)) :=
  List.Shortlex.wf wellFounded_lt

theorem Redex.swap_lt {w : List (Fin n)} (r : Redex w) :
    List.Shortlex (· < ·) (r.pre ++ r.low :: r.high :: r.post) w := by
  conv_rhs => rw [r.eq_word]
  exact (List.Shortlex.of_lex (by simp) (List.Lex.rel r.inversion)).append_left r.pre

theorem Redex.correction_lt {w : List (Fin n)} (r : Redex w) (i : Fin n) :
    List.Shortlex (· < ·) (r.pre ++ i :: r.post) w := by
  conv_rhs => rw [r.eq_word]
  apply List.Shortlex.of_length_lt
  simp

/-- One well-founded recursion step: a sorted singleton, or a swap plus bracket correction. -/
noncomputable def normalFormStep (b : Basis (Fin n) R L) (w : List (Fin n))
    (rec : ∀ v, List.Shortlex (· < ·) v w → (OrderedWord n →₀ R)) : OrderedWord n →₀ R := by
  classical
  exact if hs : w.SortedLE then Finsupp.single ⟨w, hs⟩ 1 else
    let r := Classical.choice (exists_redex w hs)
    rec (r.pre ++ r.low :: r.high :: r.post) r.swap_lt +
      ∑ i : Fin n, (b.repr ⁅b r.high, b r.low⁆ i) •
        rec (r.pre ++ i :: r.post) (r.correction_lt i)

/-- A terminating normal-form candidate, with one fixed redex chosen at each unsorted word. -/
noncomputable def normalForm (b : Basis (Fin n) R L) :
    List (Fin n) → (OrderedWord n →₀ R) :=
  (wordOrder_wf n).fix (normalFormStep b)

theorem normalForm_eq (b : Basis (Fin n) R L) (w : List (Fin n)) :
    normalForm b w = normalFormStep b w (fun v _ => normalForm b v) :=
  (wordOrder_wf n).fix_eq (normalFormStep b) w

/-- Every already ordered word is fixed as its single basis vector. -/
@[simp] theorem normalForm_sorted (b : Basis (Fin n) R L)
    (w : List (Fin n)) (hs : w.SortedLE) :
    normalForm b w = Finsupp.single (⟨w, hs⟩ : OrderedWord n) 1 := by
  classical
  rw [normalForm_eq]
  simp only [normalFormStep, dite_eq_left hs]




/-- Evaluate an ordered linear combination in the enveloping algebra. -/
noncomputable def normalFormEval (b : Basis (Fin n) R L) :
    (OrderedWord n →₀ R) →ₗ[R] UniversalEnvelopingAlgebra R L :=
  Finsupp.linearCombination R (fun w => word b w.val)

@[simp] theorem normalFormEval_single (b : Basis (Fin n) R L) (w : OrderedWord n) (r : R) :
    normalFormEval b (Finsupp.single w r) = r • word b w.val := by
  simp [normalFormEval]

/-- Basis expansion of a Lie element is compatible with arbitrary word context. -/
theorem context_basis_sum (b : Basis (Fin n) R L) (p q : List (Fin n)) (x : L) :
    ∑ i : Fin n, b.repr x i • word b (p ++ i :: q) =
      word b p * UniversalEnvelopingAlgebra.ι R x * word b q := by
  let f : L →ₗ[R] UniversalEnvelopingAlgebra R L :=
    { toFun := fun x => word b p * UniversalEnvelopingAlgebra.ι R x * word b q
      map_add' := by intros; simp [mul_add, add_mul]
      map_smul' := by intros; simp }
  have h := congrArg f (b.sum_repr x)
  rw [map_sum] at h
  simpa only [map_smul, f, LinearMap.coe_mk, AddHom.coe_mk, word_append, word_cons, mul_assoc] using h

/-- The chosen reductions preserve the represented element of the enveloping algebra.
This is soundness only, not uniqueness of normal forms. -/
theorem normalForm_sound (b : Basis (Fin n) R L) (w : List (Fin n)) :
    normalFormEval b (normalForm b w) = word b w := by
  classical
  induction w using (wordOrder_wf n).induction with
  | h w ih =>
    by_cases hs : w.SortedLE
    · rw [normalForm_sorted b w hs, normalFormEval_single]
      simp
    · rw [normalForm_eq]
      simp only [normalFormStep, dite_eq_right hs]
      let r := Classical.choice (exists_redex w hs)
      change normalFormEval b
        (normalForm b (r.pre ++ r.low :: r.high :: r.post) +
          ∑ i : Fin n, b.repr ⁅b r.high, b r.low⁆ i • normalForm b (r.pre ++ i :: r.post)) = _
      simp only [map_add, map_sum, map_smul, ih _ r.swap_lt, ih _ (r.correction_lt _)]
      rw [context_basis_sum]
      conv_rhs => rw [r.eq_word]
      simpa only [word_append, word_cons, mul_assoc] using
        (swap_context (word b r.pre) (word b r.post) (b r.high) (b r.low)).symm
end BGG.PBW


