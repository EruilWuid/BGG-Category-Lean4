import BGG.Examples.Sl3.Coroots
import BGG.Weight.WeylBruhat

/-! A proved simple-root base for the actual root system of sl3. -/
noncomputable section
namespace BGG.Examples.Sl3
open LieAlgebra LieAlgebra.IsKilling
open scoped Classical

/-- The two actual simple-root indices. -/
def simpleSupport : Finset cartan.root :=
  {matrixRoot 0 1 (by decide), matrixRoot 1 2 (by decide)}

/-- The actual two simple-root indices are distinct. -/
theorem simpleRoots_ne : matrixRoot 0 1 (by decide) ≠ matrixRoot 1 2 (by decide) := by
  intro he
  have hh := (matrixRoot_injective _ _ _ _ _ _ he).1
  norm_num at hh

/-- The actual simple-root functionals are linearly independent. -/
theorem simpleRoots_independent :
    LinearIndepOn ℂ (rootSystem cartan).root (simpleSupport : Set cartan.root) := by
  rw [simpleSupport, Finset.coe_pair, LinearIndepOn.pair_iff _ simpleRoots_ne]
  intro c d he
  have h1 := congrArg (fun f : cartan →ₗ[ℂ] ℂ => f (simpleCoroot 0)) he
  have h2 := congrArg (fun f : cartan →ₗ[ℂ] ℂ => f (simpleCoroot 1)) he
  norm_num [rootSystem_matrixRoot, matrixRoot, matrixWeight, rootWeight, simpleCoroot, diagonal,
    Matrix.diagonal_apply] at h1 h2
  constructor
  · linear_combination (2 / 3 : ℂ) * h1 + (1 / 3 : ℂ) * h2
  · linear_combination (1 / 3 : ℂ) * h1 + (2 / 3 : ℂ) * h2

/-- The corresponding actual coroots are linearly independent. -/
theorem simpleCoroots_independent :
    LinearIndepOn ℂ (rootSystem cartan).coroot (simpleSupport : Set cartan.root) := by
  rw [simpleSupport, Finset.coe_pair, LinearIndepOn.pair_iff _ simpleRoots_ne]
  intro c d he
  have h1 := congrArg (fun h : cartan => h.val.val 0 0) he
  have h2 := congrArg (fun h : cartan => h.val.val 2 2) he
  norm_num [rootSystem_coroot_apply, coroot_matrixRoot, matrixCoroot,
    SpecialLinear.val_singleSubSingle, Matrix.single_apply] at h1 h2
  exact ⟨h1, h2⟩

/-- Every actual root has coefficients of one sign in the two proposed simple roots. -/
theorem roots_signed_span (a : cartan.root) :
    (rootSystem cartan).root a ∈ AddSubmonoid.closure
      ((rootSystem cartan).root '' (simpleSupport : Set cartan.root)) ∨
    -(rootSystem cartan).root a ∈ AddSubmonoid.closure
      ((rootSystem cartan).root '' (simpleSupport : Set cartan.root)) := by
  let C := AddSubmonoid.closure ((rootSystem cartan).root '' (simpleSupport : Set cartan.root))
  have h1 : rootWeight 0 1 ∈ C := by
    rw [← rootSystem_matrixRoot 0 1 (by decide)]
    exact AddSubmonoid.subset_closure ⟨_, by simp [simpleSupport], rfl⟩
  have h2 : rootWeight 1 2 ∈ C := by
    rw [← rootSystem_matrixRoot 1 2 (by decide)]
    exact AddSubmonoid.subset_closure ⟨_, by simp [simpleSupport], rfl⟩
  have h3 : rootWeight 0 2 ∈ C := by
    rw [highestRoot_eq]
    exact C.add_mem h1 h2
  obtain ⟨i, j, hij, rfl⟩ := root_exhaustive a
  rw [rootSystem_matrixRoot]
  change rootWeight i j ∈ C ∨ -rootWeight i j ∈ C
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  · exact Or.inl h1
  · exact Or.inl h3
  · exact Or.inr (by simpa [rootWeight_swap 0 1] using h1)
  · exact Or.inl h2
  · exact Or.inr (by simpa [rootWeight_swap 0 2] using h3)
  · exact Or.inr (by simpa [rootWeight_swap 1 2] using h2)

/-- Every actual coroot has coefficients of one sign in the two simple coroots. -/
theorem coroots_signed_span (a : cartan.root) :
    (rootSystem cartan).coroot a ∈ AddSubmonoid.closure
      ((rootSystem cartan).coroot '' (simpleSupport : Set cartan.root)) ∨
    -(rootSystem cartan).coroot a ∈ AddSubmonoid.closure
      ((rootSystem cartan).coroot '' (simpleSupport : Set cartan.root)) := by
  let C := AddSubmonoid.closure ((rootSystem cartan).coroot '' (simpleSupport : Set cartan.root))
  have h1 : matrixCoroot 0 1 ∈ C := by
    rw [← coroot_matrixRoot 0 1 (by decide)]
    exact AddSubmonoid.subset_closure ⟨_, by simp [simpleSupport], rfl⟩
  have h2 : matrixCoroot 1 2 ∈ C := by
    rw [← coroot_matrixRoot 1 2 (by decide)]
    exact AddSubmonoid.subset_closure ⟨_, by simp [simpleSupport], rfl⟩
  have h3 : matrixCoroot 0 2 ∈ C := by
    rw [← matrixCoroot_add 0 1 2]
    exact C.add_mem h1 h2
  obtain ⟨i, j, hij, rfl⟩ := root_exhaustive a
  rw [rootSystem_coroot_apply, coroot_matrixRoot]
  change matrixCoroot i j ∈ C ∨ -matrixCoroot i j ∈ C
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  · exact Or.inl h1
  · exact Or.inl h3
  · exact Or.inr (by simpa [matrixCoroot_swap 0 1] using h1)
  · exact Or.inl h2
  · exact Or.inr (by simpa [matrixCoroot_swap 0 2] using h3)
  · exact Or.inr (by simpa [matrixCoroot_swap 1 2] using h2)

/-- The actual two-root base, with all axioms proved from matrices. -/
def standardBase : (rootSystem cartan).Base where
  support := simpleSupport
  linearIndepOn_root := simpleRoots_independent
  linearIndepOn_coroot := simpleCoroots_independent
  root_mem_or_neg_mem := roots_signed_span
  coroot_mem_or_neg_mem := coroots_signed_span

end BGG.Examples.Sl3

