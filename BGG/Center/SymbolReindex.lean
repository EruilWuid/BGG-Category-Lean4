import BGG.Center.SymbolAdjoint

/-! Reindexing and nonvanishing of highest PBW symbols. -/
noncomputable section
namespace BGG.Center
open Module MvPolynomial BGG.PBW
variable {R L I J : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem generatorPolynomial_rename (b : Basis I R L) (e : I ≃ J) (x : L) :
    MvPolynomial.rename e (generatorPolynomial b x) = generatorPolynomial (b.reindex e) x := by
  have he : (MvPolynomial.rename e).toLinearMap.comp (generatorPolynomial b) =
      generatorPolynomial (b.reindex e) := by
    apply b.ext
    intro i
    change MvPolynomial.rename e (generatorPolynomial b (b i)) = _
    rw [generatorPolynomial_basis, rename_X]
    rw [show b i = b.reindex e (e i) by simp]
    rw [generatorPolynomial_basis]
  exact LinearMap.congr_fun he x

/-- Polynomial adjoint actions commute with relabelling a basis. -/
theorem adjointPolynomial_rename (b : Basis I R L) (e : I ≃ J) (x : L)
    (p : MvPolynomial I R) :
    adjointPolynomial (b.reindex e) x (MvPolynomial.rename e p) =
      MvPolynomial.rename e (adjointPolynomial b x p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [Derivation.map_algebraMap]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, (adjointPolynomial (b.reindex e) x).leibniz,
      (adjointPolynomial b x).leibniz, map_add, smul_eq_mul, adjointPolynomial_X, hp,
      generatorPolynomial_rename, Basis.reindex_apply, Equiv.symm_apply_apply]

/-- A nonzero polynomial has a nonzero highest homogeneous component, including degree zero. -/
theorem highestHomogeneousComponent_ne_zero {p : MvPolynomial I R} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup p.support
    (by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro he
      apply hp
      ext d
      have hn : d ∉ p.support := by rw [he]; simp
      simpa using MvPolynomial.notMem_support_iff.mp hn)
    Finsupp.degree
  have he' : d.degree = p.totalDegree := he.symm
  intro hz
  have h := congrArg (fun q : MvPolynomial I R => q.coeff d) hz
  simp only [coeff_homogeneousComponent, he', ite_true, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at h
  exact (mem_support_iff.mp hd) h

variable {n : ℕ}
/-- The total-degree PBW symbol of a nonzero enveloping element is nonzero. -/
theorem polynomialSymbol_totalDegree_ne_zero (b : Basis (Fin n) R L)
    {u : UniversalEnvelopingAlgebra R L} (hu : u ≠ 0) :
    polynomialSymbol b (polynomialCoordinates b u).totalDegree u ≠ 0 :=
  highestHomogeneousComponent_ne_zero ((polynomialCoordinates b).map_ne_zero_iff.mpr hu)

/-- Every nonzero enveloping element has a nonzero highest symbol at a valid degree bound. -/
theorem exists_nonzero_polynomialSymbol (b : Basis (Fin n) R L)
    {u : UniversalEnvelopingAlgebra R L} (hu : u ≠ 0) :
    ∃ d, u ∈ wordFiltration b d ∧ polynomialSymbol b d u ≠ 0 := by
  refine ⟨(polynomialCoordinates b u).totalDegree,
    (mem_wordFiltration_iff_totalDegree b _ u).mpr le_rfl, ?_⟩
  apply highestHomogeneousComponent_ne_zero
  exact (polynomialCoordinates b).map_ne_zero_iff.mpr hu

/-- The highest symbol stays invariant after passing to any finite basis index type. -/
theorem polynomialSymbol_central_invariant_reindex (b : Basis (Fin n) R L)
    (e : Fin n ≃ I) {d : ℕ} (z : Subalgebra.center R (UniversalEnvelopingAlgebra R L))
    (hz : z.val ∈ wordFiltration b d) (x : L) :
    adjointPolynomial (b.reindex e) x (MvPolynomial.rename e (polynomialSymbol b d z.val)) = 0 := by
  rw [adjointPolynomial_rename, polynomialSymbol_central_invariant b z hz x, map_zero]
end BGG.Center

