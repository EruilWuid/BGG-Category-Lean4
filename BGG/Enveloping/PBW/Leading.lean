import BGG.Enveloping.PBW.Basis

/-! The highest-degree part of PBW normalization is ordinary sorting. -/
noncomputable section
namespace BGG.PBW
open Module
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- At or above the input degree, normalization has exactly the coefficient of its
commutative monomial. In particular, every other term has strictly smaller degree. -/
theorem normalForm_top_coefficient (b : Basis (Fin n) R L) (w : List (Fin n))
    (t : OrderedWord n) (ht : w.length ≤ t.val.length) :
    normalForm b w t = if t.val.Perm w then 1 else 0 := by
  classical
  induction w using (wordOrder_wf n).induction with
  | h w ih =>
    by_cases hs : w.SortedLE
    · rw [normalForm_sorted b w hs]
      by_cases he : t.val.Perm w
      · have heq : t = (⟨w, hs⟩ : OrderedWord n) :=
          Subtype.ext (List.Perm.eq_of_sortedLE t.property hs he)
        subst t
        simp
      · have hne : (⟨w, hs⟩ : OrderedWord n) ≠ t := by
          intro h
          apply he
          rw [← h]
        simp [hne, he]
    · rw [normalForm_eq]
      simp only [normalFormStep, dite_eq_right hs]
      let r := Classical.choice (exists_redex w hs)
      change (normalForm b (r.pre ++ r.low :: r.high :: r.post) +
        ∑ i : Fin n, b.repr ⁅b r.high, b r.low⁆ i •
          normalForm b (r.pre ++ i :: r.post)) t = _
      have hlen : w.length = r.pre.length + r.post.length + 2 := by
        conv_lhs => rw [r.eq_word]
        simp; omega
      have hp : (r.pre ++ r.low :: r.high :: r.post).Perm w := by
        conv_rhs => rw [r.eq_word]
        exact (List.Perm.swap r.high r.low r.post).append_left r.pre
      have hz (i : Fin n) : normalForm b (r.pre ++ i :: r.post) t = 0 := by
        rw [ih _ (r.correction_lt i) (by simp; omega)]
        apply ite_eq_right
        intro h
        have := h.length_eq
        simp at this
        omega
      rw [Finsupp.add_apply, ih _ r.swap_lt (by simpa only [hp.length_eq] using ht)]
      simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, hz, smul_zero, Finset.sum_const_zero,
        add_zero]
      congr 1
      exact propext ⟨fun h => h.trans hp, fun h => h.trans hp.symm⟩

/-- Normalization cannot increase word length. -/
theorem normalForm_apply_eq_zero_of_length_lt (b : Basis (Fin n) R L)
    (w : List (Fin n)) (t : OrderedWord n) (h : w.length < t.val.length) :
    normalForm b w t = 0 := by
  rw [normalForm_top_coefficient b w t h.le]
  apply ite_eq_right
  intro hp
  have := hp.length_eq
  omega

/-- The leading sorted word has coefficient one, over any commutative base ring. -/
theorem normalForm_sorted_top (b : Basis (Fin n) R L) (w : List (Fin n)) :
    normalForm b w ⟨w.mergeSort (· ≤ ·), List.sortedLE_mergeSort⟩ = 1 := by
  rw [normalForm_top_coefficient]
  · simp [List.mergeSort_perm]
  · simp

end BGG.PBW



