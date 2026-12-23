import BGG.Enveloping.AssociatedPolynomial

/-! The leading homogeneous product in PBW coordinates is commutative multiplication. -/
noncomputable section
namespace BGG.PBW
open Module
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- Word degree agrees with polynomial total degree under PBW coordinates. -/
theorem mem_wordFiltration_iff_totalDegree (b : Basis (Fin n) R L) (d : ℕ)
    (x : UniversalEnvelopingAlgebra R L) :
    x ∈ wordFiltration b d ↔ (polynomialCoordinates b x).totalDegree ≤ d := by
  classical
  rw [mem_wordFiltration_iff]
  constructor
  · intro hx
    apply Finset.sup_le
    intro a ha
    obtain ⟨w, rfl⟩ := (orderedWordEquivExponent n).surjective a
    change (wordExponent w.val).degree ≤ d
    rw [wordExponent_degree]
    by_contra hn
    have hc := MvPolynomial.mem_support_iff.mp ha
    apply hc
    change (polynomialCoordinates b x).coeff (wordExponent w.val) = 0
    rw [polynomialCoordinates_coeff]
    exact hx w (by omega)
  · intro hx w hw
    by_contra hn
    have hc : wordExponent w.val ∈ (polynomialCoordinates b x).support := by
      rw [MvPolynomial.mem_support_iff, polynomialCoordinates_coeff]
      exact hn
    have hd := MvPolynomial.le_totalDegree hc
    change (wordExponent w.val).degree ≤ _ at hd
    rw [wordExponent_degree] at hd
    omega

/-- At the sum of the two degree bounds, the product is the ordinary polynomial product. -/
theorem polynomialCoordinates_mul_top_coefficient (b : Basis (Fin n) R L) {i j : ℕ}
    {x y : UniversalEnvelopingAlgebra R L} (hx : x ∈ wordFiltration b i)
    (hy : y ∈ wordFiltration b j) (a : Fin n →₀ ℕ) (ha : i + j ≤ a.degree) :
    (polynomialCoordinates b (x * y)).coeff a =
      (polynomialCoordinates b x * polynomialCoordinates b y).coeff a := by
  classical
  rw [wordFiltration_eq_ordered_span] at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      rw [← word_append, polynomialCoordinates_orderedWord, polynomialCoordinates_orderedWord,
        MvPolynomial.monomial_mul_monomial, one_mul, ← wordExponent_append]
      exact polynomialCoordinates_word_top_coefficient b (u.val ++ v.val) a
        (by simp only [List.length_append]; omega)
    | zero => simp
    | add x y _ _ hx hy => simp only [mul_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
    | smul r x _ hx =>
      simp only [mul_smul_comm, map_smul, MvPolynomial.coeff_smul, hx]
  | zero => simp
  | add x y _ _ hx hy => simp only [add_mul, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
  | smul r x _ hx =>
    simp only [smul_mul_assoc, map_smul, MvPolynomial.coeff_smul, hx]

end BGG.PBW

