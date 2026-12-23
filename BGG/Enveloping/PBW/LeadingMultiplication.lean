import BGG.Enveloping.FiltrationMultiplication

/-! Multiplicativity of PBW leading terms. -/
noncomputable section
namespace BGG.PBW
open Module MonomialOrder
open scoped MonomialOrder
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- Over a domain, multiplication in PBW coordinates has the same leading exponent
as ordinary commutative polynomial multiplication. -/
theorem polynomialCoordinates_mul_degree [NoZeroDivisors R]
    (b : Basis (Fin n) R L) (x y : UniversalEnvelopingAlgebra R L)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    degLex.degree (polynomialCoordinates b (x * y)) =
      degLex.degree (polynomialCoordinates b x) + degLex.degree (polynomialCoordinates b y) := by
  classical
  let p := polynomialCoordinates b x
  let q := polynomialCoordinates b y
  have hp : p ≠ 0 := by simpa [p] using hx
  have hq : q ≠ 0 := by simpa [q] using hy
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  have htop : ∀ a : Fin n →₀ ℕ, p.totalDegree + q.totalDegree ≤ a.degree →
      (polynomialCoordinates b (x * y)).coeff a = (p * q).coeff a := by
    intro a ha
    apply polynomialCoordinates_mul_top_coefficient b _ _ a ha
    · exact (mem_wordFiltration_iff_totalDegree b _ x).mpr le_rfl
    · exact (mem_wordFiltration_iff_totalDegree b _ y).mpr le_rfl
  have hd : (degLex.degree (p * q)).degree = p.totalDegree + q.totalDegree := by
    rw [degLex.degree_mul hp hq, map_add,
      MvPolynomial.degree_degLexDegree, MvPolynomial.degree_degLexDegree]
  have he : degLex.degree (polynomialCoordinates b (x * y)) = degLex.degree (p * q) := by
    apply degLex.toSyn.injective
    apply le_antisymm
    · apply degLex.degree_le_iff.mpr
      intro a ha
      by_contra hn
      have hlt : degLex.degree (p * q) ≺[degLex] a := lt_of_not_ge hn
      have hda : p.totalDegree + q.totalDegree ≤ a.degree := by
        rw [← hd]
        exact Finsupp.DegLex.monotone_degree hlt.le
      have hz := degLex.coeff_eq_zero_of_lt hlt
      exact (MvPolynomial.mem_support_iff.mp ha) ((htop a hda).trans hz)
    · apply degLex.le_degree
      rw [MvPolynomial.mem_support_iff, htop _ hd.ge]
      exact degLex.coeff_degree_ne_zero_iff.mpr hpq
  rw [he, degLex.degree_mul hp hq]

/-- Leading coefficients multiply, since all commutator corrections have lower total degree. -/
theorem polynomialCoordinates_mul_leadingCoeff [NoZeroDivisors R]
    (b : Basis (Fin n) R L) (x y : UniversalEnvelopingAlgebra R L) :
    degLex.leadingCoeff (polynomialCoordinates b (x * y)) =
      degLex.leadingCoeff (polynomialCoordinates b x) *
        degLex.leadingCoeff (polynomialCoordinates b y) := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hp : polynomialCoordinates b x ≠ 0 := by simpa using hx
  have hq : polynomialCoordinates b y ≠ 0 := by simpa using hy
  rw [← degLex.leadingCoeff_mul]
  unfold MonomialOrder.leadingCoeff
  rw [polynomialCoordinates_mul_degree b x y hx hy, degLex.degree_mul hp hq]
  refine polynomialCoordinates_mul_top_coefficient b
    ((mem_wordFiltration_iff_totalDegree b _ x).mpr le_rfl)
    ((mem_wordFiltration_iff_totalDegree b _ y).mpr le_rfl) _ ?_
  rw [map_add, MvPolynomial.degree_degLexDegree, MvPolynomial.degree_degLexDegree]

/-- A canonical lift of a commutative monomial to the PBW ordered monomial. -/
def monomialLift (b : Basis (Fin n) R L) (a : Fin n →₀ ℕ) : UniversalEnvelopingAlgebra R L :=
  (polynomialCoordinates b).symm (MvPolynomial.monomial a 1)

@[simp] theorem polynomialCoordinates_monomialLift (b : Basis (Fin n) R L) (a : Fin n →₀ ℕ) :
    polynomialCoordinates b (monomialLift b a) = MvPolynomial.monomial a 1 :=
  (polynomialCoordinates b).apply_symm_apply _

theorem monomialLift_ne_zero [Nontrivial R] (b : Basis (Fin n) R L) (a : Fin n →₀ ℕ) :
    monomialLift b a ≠ 0 := by
  intro h
  have he := congrArg (polynomialCoordinates b) h
  simp at he

theorem monomialLift_mul_degree [NoZeroDivisors R] [Nontrivial R]
    (b : Basis (Fin n) R L) (a : Fin n →₀ ℕ) (x : UniversalEnvelopingAlgebra R L)
    (hx : x ≠ 0) :
    degLex.degree (polynomialCoordinates b (monomialLift b a * x)) =
      a + degLex.degree (polynomialCoordinates b x) := by
  classical
  rw [polynomialCoordinates_mul_degree b _ _ (monomialLift_ne_zero b a) hx,
    polynomialCoordinates_monomialLift]
  simp [degLex.degree_monomial]

theorem monomialLift_mul_leadingCoeff [NoZeroDivisors R]
    (b : Basis (Fin n) R L) (a : Fin n →₀ ℕ) (x : UniversalEnvelopingAlgebra R L) :
    degLex.leadingCoeff (polynomialCoordinates b (monomialLift b a * x)) =
      degLex.leadingCoeff (polynomialCoordinates b x) := by
  rw [polynomialCoordinates_mul_leadingCoeff, polynomialCoordinates_monomialLift,
    degLex.leadingCoeff_monomial, one_mul]

end BGG.PBW


