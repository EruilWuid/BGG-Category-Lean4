import BGG.Examples.Sl4.Killing

/-! The twelve roots are proved to be the actual roots of the matrix Cartan. -/
set_option maxHeartbeats 4000000
noncomputable section
namespace BGG.Examples.Sl4
open LieAlgebra LieModule

/-- Each off-diagonal matrix is an actual root-space vector. -/
theorem rootVector_mem_rootSpace (i j : Fin 4) (hij : i ≠ j) :
    rootVector i j hij ∈ rootSpace cartan (rootWeight i j) := by
  apply weightSpace_le_genWeightSpace
  exact (mem_weightSpace _ _).mpr (fun h => cartan_bracket_rootVector h i j hij)

/-- Each off-diagonal functional really occurs as an adjoint weight. -/
def matrixWeight (i j : Fin 4) (hij : i ≠ j) : Weight ℂ cartan Algebra where
  toFun := rootWeight i j
  genWeightSpace_ne_bot' := by
    intro he
    have hm := rootVector_mem_rootSpace i j hij
    change rootVector i j hij ∈ genWeightSpace Algebra (rootWeight i j) at hm
    rw [he] at hm
    exact rootVector_ne_zero i j hij hm

/-- The twelve matrix functionals are nonzero. -/
theorem matrixWeight_isNonZero (i j : Fin 4) (hij : i ≠ j) :
    (matrixWeight i j hij).IsNonZero := by
  intro hz
  have he := congrFun hz (⟨diagonal 1 2 3, diagonal_mem_cartan 1 2 3⟩ : cartan)
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals norm_num [matrixWeight, rootWeight, diagonal, Matrix.diagonal_apply] at he

/-- The genuine root indexed by an ordered pair of distinct matrix indices. -/
def matrixRoot (i j : Fin 4) (hij : i ≠ j) : cartan.root :=
  ⟨matrixWeight i j hij, by simpa [LieSubalgebra.root] using matrixWeight_isNonZero i j hij⟩

/-- A nonzero entry of a root vector determines its actual root functional. -/
theorem root_eq_of_entry (a : cartan.root) (x : Algebra)
    (hx : x ∈ rootSpace cartan a.val) (i j : Fin 4) (hij : x.val i j ≠ 0) :
    ∀ h : cartan, a.val h = rootWeight i j h := by
  intro h
  have he := congrArg (fun z : Algebra => z.val i j)
    (IsKilling.lie_eq_smul_of_mem_rootSpace hx h)
  change (⁅h.val, x⁆ : Algebra).val i j = (a.val h • x).val i j at he
  rw [diagonal_bracket_entry _ _ h.property] at he
  change (rootWeight i j h) * x.val i j = a.val h * x.val i j at he
  exact (mul_right_cancel₀ hij he).symm

/-- Every actual root is one of the twelve off-diagonal matrix weights. -/
theorem root_exhaustive (a : cartan.root) :
    ∃ i j : Fin 4, ∃ hij : i ≠ j, a = matrixRoot i j hij := by
  obtain ⟨x, hx, hx0⟩ := a.val.exists_ne_zero
  have hex : ∃ i j : Fin 4, x.val i j ≠ 0 := by
    by_contra! h
    apply hx0
    apply Subtype.ext
    ext i j
    exact h i j
  obtain ⟨i, j, hij⟩ := hex
  have he := root_eq_of_entry a x hx i j hij
  have hne : i ≠ j := by
    intro heq
    subst j
    apply LieSubalgebra.isNonZero_coe_root a
    funext h
    simpa [rootWeight] using he h
  refine ⟨i, j, hne, ?_⟩
  apply Subtype.ext
  apply Weight.ext
  exact he

/-- Distinct ordered matrix indices give distinct actual roots. -/
theorem matrixRoot_injective (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l)
    (he : matrixRoot i j hij = matrixRoot k l hkl) : i = k ∧ j = l := by
  have h1 := congrArg (fun a : cartan.root => a.val (simpleCoroot 0)) he
  have h2 := congrArg (fun a : cartan.root => a.val (simpleCoroot 1)) he
  have h3 := congrArg (fun a : cartan.root => a.val (simpleCoroot 2)) he
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [matrixRoot, matrixWeight, rootWeight, simpleCoroot, diagonal,
      Matrix.diagonal_apply] at *
  all_goals exact (hij rfl).elim

/-- The actual root type is equivalent to ordered pairs of distinct indices. -/
def rootEquivPairs : cartan.root ≃ {p : Fin 4 × Fin 4 // p.1 ≠ p.2} :=
  Equiv.symm (Equiv.ofBijective
    (fun p => matrixRoot p.val.1 p.val.2 p.property) (by
      constructor
      · intro p q hpq
        obtain ⟨h1, h2⟩ := matrixRoot_injective _ _ _ _ _ _ hpq
        exact Subtype.ext (Prod.ext h1 h2)
      · intro a
        obtain ⟨i, j, hij, he⟩ := root_exhaustive a
        exact ⟨⟨(i, j), hij⟩, he.symm⟩))

/-- There are exactly twelve roots of the actual matrix Cartan. -/
theorem card_roots : Fintype.card cartan.root = 12 := by
  rw [Fintype.card_congr rootEquivPairs]
  decide

end BGG.Examples.Sl4





