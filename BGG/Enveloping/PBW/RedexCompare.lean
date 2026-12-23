import Mathlib.Data.List.Basic

/-!
# Relative positions of two adjacent-letter occurrences

Two decompositions of the same word around a pair of adjacent letters have
identical, overlapping, or disjoint distinguished pairs. No ordering or
decidable equality on the alphabet is required.
-/
namespace BGG.PBW

/-- Classify two adjacent-letter occurrences in a common word into the five
possibilities: equal; the second overlaps to the right; the second is disjoint
to the right; the first overlaps to the right; the first is disjoint to the right. -/
theorem redex_compare {α : Type*} {p p' q q' : List α} {a b c d : α}
    (h : p ++ a :: b :: q = p' ++ c :: d :: q') :
    (p = p' ∧ a = c ∧ b = d ∧ q = q') ∨
    (p' = p ++ [a] ∧ c = b ∧ q = d :: q') ∨
    (∃ m, p' = p ++ a :: b :: m ∧ q = m ++ c :: d :: q') ∨
    (p = p' ++ [c] ∧ a = d ∧ q' = b :: q) ∨
    (∃ m, p = p' ++ c :: d :: m ∧ q' = m ++ a :: b :: q) := by
  rcases List.append_eq_append_iff.mp h with ⟨r, hp, ht⟩ | ⟨r, hp, ht⟩
  · cases r with
    | nil =>
        simp only [List.append_nil] at hp
        simp only [List.nil_append, List.cons.injEq] at ht
        exact Or.inl ⟨hp.symm, ht.1, ht.2.1, ht.2.2⟩
    | cons x r =>
        cases r with
        | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
            obtain ⟨rfl, hbc, hq⟩ := ht
            exact Or.inr (Or.inl ⟨hp, hbc.symm, hq⟩)
        | cons y m =>
            simp only [List.cons_append, List.cons.injEq] at ht
            obtain ⟨rfl, rfl, hq⟩ := ht
            exact Or.inr (Or.inr (Or.inl ⟨m, hp, hq⟩))
  · cases r with
    | nil =>
        simp only [List.append_nil] at hp
        simp only [List.nil_append, List.cons.injEq] at ht
        exact Or.inl ⟨hp, ht.1.symm, ht.2.1.symm, ht.2.2.symm⟩
    | cons x r =>
        cases r with
        | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
            obtain ⟨rfl, hda, hq⟩ := ht
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hda.symm, hq⟩)))
        | cons y m =>
            simp only [List.cons_append, List.cons.injEq] at ht
            obtain ⟨rfl, rfl, hq⟩ := ht
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, hp, hq⟩)))

end BGG.PBW
