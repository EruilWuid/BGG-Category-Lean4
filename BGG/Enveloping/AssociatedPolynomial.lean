import BGG.Enveloping.Associated
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Multiset.Sort
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-! Polynomial coordinates for PBW, as a linear equivalence (not an algebra map). -/
noncomputable section
namespace BGG.PBW
open Module
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- Multiplicities of the letters of a word. -/
def wordExponent (w : List (Fin n)) : Fin n →₀ ℕ :=
  (w : Multiset (Fin n)).toFinsupp

@[simp] theorem wordExponent_append (u v : List (Fin n)) :
    wordExponent (u ++ v) = wordExponent u + wordExponent v := by
  simp [wordExponent, ← Multiset.coe_add]

@[simp] theorem wordExponent_degree (w : List (Fin n)) :
    (wordExponent w).degree = w.length := by
  change (wordExponent w).sum (fun _ a => a) = w.length
  exact Multiset.toFinsupp_sum_eq (w : Multiset (Fin n))

theorem wordExponent_eq_iff (u v : List (Fin n)) :
    wordExponent u = wordExponent v ↔ u.Perm v := by
  simp [wordExponent, Multiset.toFinsupp.injective.eq_iff, Multiset.coe_eq_coe]

/-- An ordered word and a commutative monomial carry the same combinatorial data. -/
def orderedWordEquivExponent (n : ℕ) : OrderedWord n ≃ (Fin n →₀ ℕ) where
  toFun w := wordExponent w.val
  invFun a := ⟨a.toMultiset.sort (· ≤ ·),
    List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)⟩
  left_inv w := by
    apply Subtype.ext
    apply List.Perm.eq_of_sortedLE
      (List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)) w.property
    apply Multiset.coe_eq_coe.mp
    simp only [wordExponent, Multiset.toFinsupp_toMultiset, Multiset.coe_sort]
    exact Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)
  right_inv a := by simp [wordExponent]

/-- Polynomial PBW coordinates; multiplication agrees only in highest degree. -/
def polynomialCoordinates (b : Basis (Fin n) R L) :
    UniversalEnvelopingAlgebra R L ≃ₗ[R] MvPolynomial (Fin n) R :=
  (pbwEquiv b).symm.trans ((Finsupp.mapDomain.linearEquiv R R (orderedWordEquivExponent n)).trans
    (AddMonoidAlgebra.coeffLinearEquiv R).symm)

@[simp] theorem pbwEquiv_symm_apply (b : Basis (Fin n) R L)
    (x : UniversalEnvelopingAlgebra R L) : (pbwEquiv b).symm x = coordinates b x := by
  apply (pbwEquiv b).injective
  simp

@[simp] theorem polynomialCoordinates_coeff (b : Basis (Fin n) R L)
    (x : UniversalEnvelopingAlgebra R L) (w : OrderedWord n) :
    (polynomialCoordinates b x).coeff (wordExponent w.val) = coordinates b x w := by
  change Finsupp.mapDomain (orderedWordEquivExponent n) ((pbwEquiv b).symm x)
    (orderedWordEquivExponent n w) = _
  rw [Finsupp.mapDomain_apply_of_injective (orderedWordEquivExponent n).injective,
    pbwEquiv_symm_apply]

@[simp] theorem polynomialCoordinates_orderedWord (b : Basis (Fin n) R L)
    (w : OrderedWord n) :
    polynomialCoordinates b (word b w.val) = MvPolynomial.monomial (wordExponent w.val) 1 := by
  apply MvPolynomial.ext
  intro a
  obtain ⟨t, rfl⟩ := (orderedWordEquivExponent n).surjective a
  change (polynomialCoordinates b (word b w.val)).coeff (wordExponent t.val) = _
  rw [polynomialCoordinates_coeff, normalFormFromEnveloping_word, normalForm_sorted b w.val w.property]
  rw [MvPolynomial.coeff_monomial]
  change _ = if wordExponent w.val = wordExponent t.val then 1 else 0
  have he : wordExponent w.val = wordExponent t.val ↔ w = t :=
    (orderedWordEquivExponent n).injective.eq_iff
  simp [Finsupp.single_apply, he]

/-- The polynomial leading component of every word is its commutative monomial. -/
theorem polynomialCoordinates_word_top_coefficient (b : Basis (Fin n) R L)
    (w : List (Fin n)) (a : Fin n →₀ ℕ) (ha : w.length ≤ a.degree) :
    (polynomialCoordinates b (word b w)).coeff a =
      (MvPolynomial.monomial (wordExponent w) (1 : R)).coeff a := by
  obtain ⟨t, rfl⟩ := (orderedWordEquivExponent n).surjective a
  change w.length ≤ (wordExponent t.val).degree at ha
  rw [wordExponent_degree] at ha
  change (polynomialCoordinates b (word b w)).coeff (wordExponent t.val) = _
  rw [polynomialCoordinates_coeff, normalFormFromEnveloping_word, normalForm_top_coefficient b w t ha]
  rw [MvPolynomial.coeff_monomial]
  change _ = if wordExponent w = wordExponent t.val then 1 else 0
  simp only [wordExponent_eq_iff, List.perm_comm]

end BGG.PBW



