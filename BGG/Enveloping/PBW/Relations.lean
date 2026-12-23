import BGG.Enveloping.PBW.NormalForm

namespace BGG.PBW
open Module
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- At length two there is only one possible inverted adjacent pair. -/
theorem normalForm_pair (b : Basis (Fin n) R L) (i j : Fin n) (hij : j < i) :
    normalForm b [i, j] = normalForm b [j, i] +
      ∑ k : Fin n, b.repr ⁅b i, b j⁆ k • normalForm b [k] := by
  classical
  have hn : ¬([i, j] : List (Fin n)).SortedLE := by
    simpa [List.sortedLE_iff_pairwise] using (not_le.mpr hij)
  let r := Classical.choice (exists_redex [i, j] hn)
  have hlen := congrArg List.length r.eq_word
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hp : r.pre = [] := List.length_eq_zero_iff.mp (by omega)
  have hq : r.post = [] := List.length_eq_zero_iff.mp (by omega)
  have he : i = r.high ∧ j = r.low := by
    simpa only [hp, hq, List.nil_append, List.cons.injEq, and_true] using r.eq_word
  rw [normalForm_eq]
  simp only [normalFormStep, dite_eq_right hn]
  change normalForm b (r.pre ++ r.low :: r.high :: r.post) +
    ∑ k : Fin n, b.repr ⁅b r.high, b r.low⁆ k • normalForm b (r.pre ++ k :: r.post) = _
  simp only [hp, hq, ← he.1, ← he.2, List.nil_append]


/-- The defining Lie relation holds for the normalizer on every two-letter word.
No external word context is claimed here. -/
theorem normalForm_pair_relation (b : Basis (Fin n) R L) (i j : Fin n) :
    normalForm b [i, j] = normalForm b [j, i] +
      ∑ k : Fin n, b.repr ⁅b i, b j⁆ k • normalForm b [k] := by
  classical
  rcases lt_trichotomy j i with h | h | h
  · exact normalForm_pair b i j h
  · subst j
    simp
  · have hneg : (∑ k : Fin n, b.repr ⁅b i, b j⁆ k • normalForm b [k]) =
        -(∑ k : Fin n, b.repr ⁅b j, b i⁆ k • normalForm b [k]) := by
      rw [← lie_skew (x := b i) (y := b j)]
      simp only [map_neg, Finsupp.neg_apply, neg_smul, Finset.sum_neg_distrib]
    rw [hneg, normalForm_pair b j i h]
    simp
end BGG.PBW

