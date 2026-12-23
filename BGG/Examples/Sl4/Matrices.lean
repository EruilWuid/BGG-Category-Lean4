import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! The actual complex trace-zero matrix algebra and its standard diagonal Cartan. -/
noncomputable section
namespace BGG.Examples.Sl4
open LieAlgebra

/-- The actual Lie algebra of complex four by four trace-zero matrices. -/
abbrev Algebra := SpecialLinear.sl (Fin 4) ℂ

/-- Every actual element has zero trace. -/
theorem trace_eq_zero (x : Algebra) : Matrix.trace x.val = 0 := x.property

/-- The three diagonal parameters of a trace-zero diagonal matrix. -/
def diagonal (a b c : ℂ) : Algebra :=
  ⟨Matrix.diagonal ![a, b, c, -a - b - c], by
    change Matrix.trace (Matrix.diagonal ![a, b, c, -a - b - c]) = 0
    simp [Matrix.trace, Fin.sum_univ_succ]⟩

/-- The bracket with a diagonal matrix is computed entry by entry. -/
theorem diagonal_bracket_entry (h x : Algebra) (hh : h.val.IsDiag) (i j : Fin 4) :
    (⁅h, x⁆ : Algebra).val i j = (h.val i i - h.val j j) * x.val i j := by
  rw [SpecialLinear.sl_bracket, ← hh.diagonal_diag]
  simp [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diag_apply]
  ring

/-- The standard diagonal trace-zero subalgebra, inside the actual matrix algebra. -/
def cartan : LieSubalgebra ℂ Algebra where
  carrier := {x | x.val.IsDiag}
  zero_mem' := Matrix.isDiag_zero
  add_mem' hx hy := hx.add hy
  smul_mem' c x hx := hx.smul c
  lie_mem' {x y} hx hy := by
    intro i j hij
    rw [diagonal_bracket_entry x y hx i j, hy hij, mul_zero]

/-- All explicitly constructed trace-zero diagonals belong to the standard subalgebra. -/
theorem diagonal_mem_cartan (a b c : ℂ) : diagonal a b c ∈ cartan :=
  Matrix.isDiag_diagonal _

/-- The standard diagonal subalgebra is actually abelian. -/
instance cartan_abelian : IsLieAbelian cartan where
  trivial h k := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    change (⁅h.val, k.val⁆ : Algebra).val i j = 0
    rw [diagonal_bracket_entry h.val k.val h.property i j]
    by_cases hij : i = j
    · subst j; simp
    · rw [k.property hij, mul_zero]

/-- A regular diagonal detects all off-diagonal entries of a normalizer element. -/
theorem cartan_normalizer : cartan.normalizer = cartan := by
  apply le_antisymm
  · intro x hx
    have hdiag : (⁅diagonal 1 2 3, x⁆ : Algebra).val.IsDiag :=
      (cartan.mem_normalizer_iff' x).mp hx (diagonal 1 2 3) (diagonal_mem_cartan 1 2 3)
    intro i j hij
    have he := hdiag hij
    change (⁅diagonal 1 2 3, x⁆ : Algebra).val i j = 0 at he
    rw [diagonal_bracket_entry _ _ (diagonal_mem_cartan 1 2 3) i j] at he
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals norm_num [diagonal, Matrix.diagonal_apply] at he
    all_goals exact he
  · exact cartan.le_normalizer

/-- The standard diagonal subalgebra satisfies the actual Cartan axioms. -/
instance cartan_isCartan : cartan.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := cartan_normalizer

/-- A genuine off-diagonal matrix root vector. -/
def rootVector (i j : Fin 4) (hij : i ≠ j) : Algebra :=
  SpecialLinear.single i j hij 1

/-- The root vector is nonzero in the actual matrix algebra. -/
theorem rootVector_ne_zero (i j : Fin 4) (hij : i ≠ j) : rootVector i j hij ≠ 0 := by
  intro h
  have he := congrArg (fun x : Algebra => x.val i j) h
  simp [rootVector] at he

/-- The actual functional epsilon_i minus epsilon_j on the diagonal Cartan. -/
def rootWeight (i j : Fin 4) : cartan →ₗ[ℂ] ℂ where
  toFun h := h.val.val i i - h.val.val j j
  map_add' h k := by
    change (h.val.val i i + k.val.val i i) - (h.val.val j j + k.val.val j j) =
      (h.val.val i i - h.val.val j j) + (k.val.val i i - k.val.val j j)
    ring
  map_smul' c h := by
    change c * h.val.val i i - c * h.val.val j j = c * (h.val.val i i - h.val.val j j)
    ring

/-- The matrix root vector has its asserted actual adjoint weight. -/
theorem cartan_bracket_rootVector (h : cartan) (i j : Fin 4) (hij : i ≠ j) :
    ⁅h.val, rootVector i j hij⁆ = rootWeight i j h • rootVector i j hij := by
  apply Subtype.ext
  ext k l
  rw [diagonal_bracket_entry _ _ h.property]
  by_cases hki : k = i <;> by_cases hlj : l = j
  · subst k; subst l; simp [rootVector, rootWeight]
  · subst k; simp [rootVector, rootWeight, Ne.symm hlj]
  · subst l; simp [rootVector, rootWeight, Ne.symm hki]
  · simp [rootVector, rootWeight, Ne.symm hki, Ne.symm hlj]

/-- The three standard simple-coroot matrices in the actual diagonal Cartan. -/
def simpleCoroot (i : Fin 3) : cartan :=
  ![⟨diagonal 1 (-1) 0, diagonal_mem_cartan _ _ _⟩,
    ⟨diagonal 0 1 (-1), diagonal_mem_cartan _ _ _⟩,
    ⟨diagonal 0 0 1, diagonal_mem_cartan _ _ _⟩] i

/-- The three standard simple-root functionals. -/
def simpleRoot (i : Fin 3) : cartan →ₗ[ℂ] ℂ :=
  ![rootWeight 0 1, rootWeight 1 2, rootWeight 2 3] i

/-- Evaluation gives the actual Cartan matrix of type A3. -/
theorem simpleRoot_simpleCoroot (i j : Fin 3) :
    simpleRoot i (simpleCoroot j) = (!![2,-1,0; -1,2,-1; 0,-1,2] : Matrix (Fin 3) (Fin 3) ℂ) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [simpleRoot, simpleCoroot, rootWeight, diagonal, Matrix.diagonal_apply]

/-- Matrix root functionals add along composable indices. -/
theorem rootWeight_add (i j k : Fin 4) : rootWeight i j + rootWeight j k = rootWeight i k := by
  ext h
  simp [rootWeight]

end BGG.Examples.Sl4
