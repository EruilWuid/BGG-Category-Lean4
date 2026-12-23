import BGG.Center.SymbolMultiplication

/-! Equivariance of PBW highest symbols under the adjoint action. -/
noncomputable section
namespace BGG.Center
open Module MvPolynomial BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

theorem polynomialSymbol_adjoint_word (b : Basis (Fin n) R L) (x : L) (w : List (Fin n)) :
    polynomialSymbol b w.length ⁅UniversalEnvelopingAlgebra.ι R x,word b w⁆ =
      adjointPolynomial b x (polynomialSymbol b w.length (word b w)) := by
  induction w with
  | nil => simp [Ring.lie_def, polynomialSymbol_apply, homogeneousComponent_of_mem (isHomogeneous_one (Fin n) R)]
  | cons i w ih =>
    have hw := word_mem_filtration b w (le_refl w.length)
    have ha := adjoint_mem_wordFiltration b x hw
    have hb := iota_mem_wordFiltration b (b i)
    have hxbi := iota_mem_wordFiltration b ⁅x,b i⁆
    rw [List.length_cons, Nat.add_comm w.length 1, word_cons]
    have hbr : ⁅UniversalEnvelopingAlgebra.ι R x,
        UniversalEnvelopingAlgebra.ι R (b i) * word b w⁆ =
        UniversalEnvelopingAlgebra.ι R ⁅x,b i⁆ * word b w +
          UniversalEnvelopingAlgebra.ι R (b i) * ⁅UniversalEnvelopingAlgebra.ι R x,word b w⁆ := by
      rw [(UniversalEnvelopingAlgebra.ι R).map_lie]
      simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
      abel
    rw [hbr, map_add, polynomialSymbol_mul b hxbi hw, polynomialSymbol_mul b hb ha,
      polynomialSymbol_mul b hb hw, polynomialSymbol_iota, polynomialSymbol_iota, ih,
      (adjointPolynomial b x).leibniz, adjointPolynomial_generator]
    simp only [smul_eq_mul]
    ring

/-- Adjoint equivariance of the highest homogeneous PBW symbol. -/
theorem polynomialSymbol_adjoint (b : Basis (Fin n) R L) (x : L) {d : ℕ}
    {u : UniversalEnvelopingAlgebra R L} (hu : u ∈ wordFiltration b d) :
    polynomialSymbol b d ⁅UniversalEnvelopingAlgebra.ι R x,u⁆ =
      adjointPolynomial b x (polynomialSymbol b d u) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w,hw,rfl⟩ := hu
    obtain he | he := lt_or_eq_of_le hw
    · rw [polynomialSymbol_eq_zero b he (word_mem_filtration b w (le_refl _)),
        polynomialSymbol_eq_zero b he (adjoint_mem_wordFiltration b x
          (word_mem_filtration b w (le_refl _))), map_zero]
    · subst d
      exact polynomialSymbol_adjoint_word b x w
  | zero => simp
  | add a c ha hc iha ihc => simp only [lie_add, map_add, iha, ihc]
  | smul r a ha ih =>
    rw [lie_smul, map_smul, map_smul, (adjointPolynomial b x).map_smul, ih]

/-- Every highest symbol of a central enveloping element is an actual adjoint invariant. -/
theorem polynomialSymbol_central_invariant (b : Basis (Fin n) R L) {d : ℕ}
    (z : Subalgebra.center R (UniversalEnvelopingAlgebra R L))
    (hz : z.val ∈ wordFiltration b d) (x : L) :
    adjointPolynomial b x (polynomialSymbol b d z.val) = 0 := by
  rw [← polynomialSymbol_adjoint b x hz]
  have hc : ⁅UniversalEnvelopingAlgebra.ι R x,z.val⁆ = 0 := by
    rw [Ring.lie_def, (Subalgebra.mem_center_iff.mp z.property) _, sub_self]
  rw [hc, map_zero]

end BGG.Center

