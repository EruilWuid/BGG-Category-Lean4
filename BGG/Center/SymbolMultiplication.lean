import BGG.Center.SymbolDegree

/-! Multiplication of highest PBW symbols in polynomial coordinates. -/
noncomputable section
namespace BGG.Center
open Module MvPolynomial BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L I : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The top component of a bounded-degree product is the product of the top components. -/
theorem homogeneousComponent_mul_top {p q : MvPolynomial I R} {i j : ℕ}
    (hp : p.totalDegree ≤ i) (hq : q.totalDegree ≤ j) :
    homogeneousComponent (i+j) (p*q) = homogeneousComponent i p * homogeneousComponent j q := by
  classical
  ext d
  by_cases hd : d.degree = i+j
  · rw [coeff_homogeneousComponent, if_pos hd, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases hpa : p.coeff a.1 = 0
    · simp [hpa]
    by_cases hqa : q.coeff a.2 = 0
    · simp [hqa]
    have ha1 : a.1.degree ≤ i := (le_totalDegree (mem_support_iff.mpr hpa)).trans hp
    have ha2 : a.2.degree ≤ j := (le_totalDegree (mem_support_iff.mpr hqa)).trans hq
    have hasum : a.1.degree + a.2.degree = i+j := by
      rw [← map_add, Finset.mem_antidiagonal.mp ha, hd]
    have hi : a.1.degree = i := by omega
    have hj : a.2.degree = j := by omega
    simp [hi,hj]
  · rw [coeff_homogeneousComponent, if_neg hd]
    exact ((homogeneousComponent_isHomogeneous i p).mul
      (homogeneousComponent_isHomogeneous j q)).coeff_eq_zero hd |>.symm

variable {n : ℕ}
/-- Homogeneous PBW symbol. -/
def polynomialSymbol (b : Basis (Fin n) R L) (d : ℕ) :
    UniversalEnvelopingAlgebra R L →ₗ[R] MvPolynomial (Fin n) R :=
  (homogeneousComponent d).comp (polynomialCoordinates b).toLinearMap

@[simp] theorem polynomialSymbol_apply (b : Basis (Fin n) R L) (d : ℕ)
    (u : UniversalEnvelopingAlgebra R L) :
    polynomialSymbol b d u = homogeneousComponent d (polynomialCoordinates b u) := rfl

theorem polynomialSymbol_mul (b : Basis (Fin n) R L) {i j : ℕ}
    {u v : UniversalEnvelopingAlgebra R L}
    (hu : u ∈ wordFiltration b i) (hv : v ∈ wordFiltration b j) :
    polynomialSymbol b (i+j) (u*v) = polynomialSymbol b i u * polynomialSymbol b j v := by
  rw [polynomialSymbol_apply, polynomialSymbol_apply, polynomialSymbol_apply,
    ← homogeneousComponent_mul_top ((mem_wordFiltration_iff_totalDegree b i u).mp hu)
      ((mem_wordFiltration_iff_totalDegree b j v).mp hv)]
  ext d
  simp only [coeff_homogeneousComponent]
  split_ifs with hd
  · exact polynomialCoordinates_mul_top_coefficient b hu hv d (by omega)
  · rfl

@[simp] theorem polynomialCoordinates_one (b : Basis (Fin n) R L) :
    polynomialCoordinates b 1 = 1 := by
  have h := polynomialCoordinates_orderedWord b ⟨[], List.sortedLE_iff_pairwise.mpr (by simp)⟩
  simpa [wordExponent] using h

@[simp] theorem polynomialCoordinates_iota (b : Basis (Fin n) R L) (x : L) :
    polynomialCoordinates b (UniversalEnvelopingAlgebra.ι R x) = generatorPolynomial b x := by
  have he : (polynomialCoordinates b).toLinearMap.comp (UniversalEnvelopingAlgebra.ι R).toLinearMap =
      generatorPolynomial b := by
    apply b.ext
    intro i
    change polynomialCoordinates b (UniversalEnvelopingAlgebra.ι R (b i)) = _
    have h := polynomialCoordinates_orderedWord b ⟨[i], List.sortedLE_iff_pairwise.mpr (by simp)⟩
    simpa [wordExponent, MvPolynomial.X] using h
  exact LinearMap.congr_fun he x

@[simp] theorem polynomialSymbol_iota (b : Basis (Fin n) R L) (x : L) :
    polynomialSymbol b 1 (UniversalEnvelopingAlgebra.ι R x) = generatorPolynomial b x := by
  rw [polynomialSymbol_apply, polynomialCoordinates_iota]
  exact homogeneousComponent_eq_self (generatorPolynomial_homogeneous b x)

/-- Symbols vanish strictly above a filtration bound. -/
theorem polynomialSymbol_eq_zero (b : Basis (Fin n) R L) {i j : ℕ} (hij : i < j)
    {u : UniversalEnvelopingAlgebra R L} (hu : u ∈ wordFiltration b i) :
    polynomialSymbol b j u = 0 :=
  homogeneousComponent_eq_zero j _ (((mem_wordFiltration_iff_totalDegree b i u).mp hu).trans_lt hij)

theorem iota_mem_wordFiltration (b : Basis I R L) (x : L) :
    UniversalEnvelopingAlgebra.ι R x ∈ wordFiltration b 1 := by
  apply BGG.PBW.basis_map_mem b (UniversalEnvelopingAlgebra.ι R).toLinearMap
  intro i
  simpa using word_mem_filtration b [i] (by simp)

/-- The adjoint action does not increase word degree. -/
theorem adjoint_mem_wordFiltration (b : Basis I R L) (x : L) {d : ℕ}
    {u : UniversalEnvelopingAlgebra R L} (hu : u ∈ wordFiltration b d) :
    ⁅UniversalEnvelopingAlgebra.ι R x,u⁆ ∈ wordFiltration b d :=
  commutator_mem_wordFiltration b (by omega) (iota_mem_wordFiltration b x) hu
end BGG.Center


