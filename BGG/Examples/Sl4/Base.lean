import BGG.Examples.Sl4.Coroots
import BGG.Weight.WeylBruhat

noncomputable section
namespace BGG.Examples.Sl4
open LieAlgebra LieAlgebra.IsKilling
open scoped Classical
set_option maxHeartbeats 1000000

/-- The three adjacent matrix-root indices. -/
def simpleIndex (i : Fin 3) : cartan.root :=
  matrixRoot i.castSucc i.succ (by
    intro he
    have hh := congrArg (fun j : Fin 4 => j.val) he
    simp at hh)

/-- Adjacent matrix-root indices are distinct. -/
theorem simpleIndex_injective : Function.Injective simpleIndex := by
  intro i j he
  have hh := (matrixRoot_injective _ _ _ _ _ _ he).1
  exact Fin.ext (congrArg (fun k : Fin 4 => k.val) hh)

/-- The actual three-root support of the standard base. -/
def simpleSupport : Finset cartan.root := Finset.univ.image simpleIndex

/-- Its underlying set is exactly the range of the adjacent roots. -/
theorem simpleSupport_coe : (simpleSupport : Set cartan.root) = Set.range simpleIndex := by
  simp [simpleSupport]

/-- The root-system functionals at the three adjacent indices are the standard matrix functionals. -/
theorem root_simpleIndex (i : Fin 3) : (rootSystem cartan).root (simpleIndex i) = simpleRoot i := by
  fin_cases i <;> rw [simpleIndex,rootSystem_matrixRoot] <;> rfl

/-- The canonical coroots at these indices are the standard coroot matrices. -/
theorem coroot_simpleIndex (i : Fin 3) : (rootSystem cartan).coroot (simpleIndex i) = simpleCoroot i := by
  rw [simpleIndex,rootSystem_coroot_apply,coroot_matrixRoot,simpleCoroot_eq]
  fin_cases i <;> rfl

/-- The three standard root functionals are linearly independent. -/
theorem simpleRoot_independent : LinearIndependent ℂ simpleRoot := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have h0 := congrArg (fun f : cartan →ₗ[ℂ] ℂ => f (simpleCoroot 0)) hc
  have h1 := congrArg (fun f : cartan →ₗ[ℂ] ℂ => f (simpleCoroot 1)) hc
  have h2 := congrArg (fun f : cartan →ₗ[ℂ] ℂ => f (simpleCoroot 2)) hc
  simp [Fin.sum_univ_succ,simpleRoot_simpleCoroot] at h0 h1 h2
  intro i
  fin_cases i
  · change c 0 = 0
    linear_combination (3/4:ℂ)*h0+(1/2:ℂ)*h1+(1/4:ℂ)*h2
  · change c 1 = 0
    linear_combination (1/2:ℂ)*h0+h1+(1/2:ℂ)*h2
  · change c 2 = 0
    linear_combination (1/4:ℂ)*h0+(1/2:ℂ)*h1+(3/4:ℂ)*h2

/-- The standard root functionals are independent on the actual root support. -/
theorem simpleRoots_independent :
    LinearIndepOn ℂ (rootSystem cartan).root (simpleSupport : Set cartan.root) := by
  rw [simpleSupport_coe,linearIndepOn_range_iff simpleIndex_injective]
  simpa only [Function.comp_def,root_simpleIndex] using simpleRoot_independent

/-- The standard coroot matrices are linearly independent. -/
theorem simpleCoroot_independent : LinearIndependent ℂ simpleCoroot := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have h0 := congrArg (fun h : cartan => simpleRoot 0 h) hc
  have h1 := congrArg (fun h : cartan => simpleRoot 1 h) hc
  have h2 := congrArg (fun h : cartan => simpleRoot 2 h) hc
  simp [Fin.sum_univ_succ,simpleRoot_simpleCoroot] at h0 h1 h2
  intro i
  fin_cases i
  · change c 0 = 0
    linear_combination (3/4:ℂ)*h0+(1/2:ℂ)*h1+(1/4:ℂ)*h2
  · change c 1 = 0
    linear_combination (1/2:ℂ)*h0+h1+(1/2:ℂ)*h2
  · change c 2 = 0
    linear_combination (1/4:ℂ)*h0+(1/2:ℂ)*h1+(3/4:ℂ)*h2

/-- The canonical coroots are independent on the actual root support. -/
theorem simpleCoroots_independent :
    LinearIndepOn ℂ (rootSystem cartan).coroot (simpleSupport : Set cartan.root) := by
  rw [simpleSupport_coe,linearIndepOn_range_iff simpleIndex_injective]
  simpa only [Function.comp_def,coroot_simpleIndex] using simpleCoroot_independent

/-- Every actual root is a sum of consecutive simple roots or its negative. -/
theorem roots_signed_span (a : cartan.root) :
    (rootSystem cartan).root a ∈ AddSubmonoid.closure
      ((rootSystem cartan).root '' (simpleSupport : Set cartan.root)) ∨
    -(rootSystem cartan).root a ∈ AddSubmonoid.closure
      ((rootSystem cartan).root '' (simpleSupport : Set cartan.root)) := by
  let C := AddSubmonoid.closure ((rootSystem cartan).root '' (simpleSupport : Set cartan.root))
  have hs (i : Fin 3) : simpleRoot i ∈ C :=
    AddSubmonoid.subset_closure ⟨simpleIndex i,by simp [simpleSupport],root_simpleIndex i⟩
  have h01 : rootWeight 0 1 ∈ C := hs 0
  have h12 : rootWeight 1 2 ∈ C := hs 1
  have h23 : rootWeight 2 3 ∈ C := hs 2
  have h02 : rootWeight 0 2 ∈ C := rootWeight_add 0 1 2 ▸ C.add_mem h01 h12
  have h13 : rootWeight 1 3 ∈ C := rootWeight_add 1 2 3 ▸ C.add_mem h12 h23
  have h03 : rootWeight 0 3 ∈ C := rootWeight_add 0 2 3 ▸ C.add_mem h02 h23
  obtain ⟨i,j,hij,rfl⟩ := root_exhaustive a
  rw [rootSystem_matrixRoot]
  change rootWeight i j ∈ C ∨ -rootWeight i j ∈ C
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  · exact Or.inl h01
  · exact Or.inl h02
  · exact Or.inl h03
  · exact Or.inr (by simpa [rootWeight_swap 0 1] using h01)
  · exact Or.inl h12
  · exact Or.inl h13
  · exact Or.inr (by simpa [rootWeight_swap 0 2] using h02)
  · exact Or.inr (by simpa [rootWeight_swap 1 2] using h12)
  · exact Or.inl h23
  · exact Or.inr (by simpa [rootWeight_swap 0 3] using h03)
  · exact Or.inr (by simpa [rootWeight_swap 1 3] using h13)
  · exact Or.inr (by simpa [rootWeight_swap 2 3] using h23)

/-- Every actual coroot is a consecutive sum of simple coroots or its negative. -/
theorem coroots_signed_span (a : cartan.root) :
    (rootSystem cartan).coroot a ∈ AddSubmonoid.closure
      ((rootSystem cartan).coroot '' (simpleSupport : Set cartan.root)) ∨
    -(rootSystem cartan).coroot a ∈ AddSubmonoid.closure
      ((rootSystem cartan).coroot '' (simpleSupport : Set cartan.root)) := by
  let C := AddSubmonoid.closure ((rootSystem cartan).coroot '' (simpleSupport : Set cartan.root))
  have hs (i : Fin 3) : simpleCoroot i ∈ C :=
    AddSubmonoid.subset_closure ⟨simpleIndex i,by simp [simpleSupport],coroot_simpleIndex i⟩
  have h01 : matrixCoroot 0 1 ∈ C := by simpa [simpleCoroot_eq] using hs 0
  have h12 : matrixCoroot 1 2 ∈ C := by simpa [simpleCoroot_eq] using hs 1
  have h23 : matrixCoroot 2 3 ∈ C := by simpa [simpleCoroot_eq] using hs 2
  have h02 : matrixCoroot 0 2 ∈ C := matrixCoroot_add 0 1 2 ▸ C.add_mem h01 h12
  have h13 : matrixCoroot 1 3 ∈ C := matrixCoroot_add 1 2 3 ▸ C.add_mem h12 h23
  have h03 : matrixCoroot 0 3 ∈ C := matrixCoroot_add 0 2 3 ▸ C.add_mem h02 h23
  obtain ⟨i,j,hij,rfl⟩ := root_exhaustive a
  rw [rootSystem_coroot_apply,coroot_matrixRoot]
  change matrixCoroot i j ∈ C ∨ -matrixCoroot i j ∈ C
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  · exact Or.inl h01
  · exact Or.inl h02
  · exact Or.inl h03
  · exact Or.inr (by simpa [matrixCoroot_swap 0 1] using h01)
  · exact Or.inl h12
  · exact Or.inl h13
  · exact Or.inr (by simpa [matrixCoroot_swap 0 2] using h02)
  · exact Or.inr (by simpa [matrixCoroot_swap 1 2] using h12)
  · exact Or.inl h23
  · exact Or.inr (by simpa [matrixCoroot_swap 0 3] using h03)
  · exact Or.inr (by simpa [matrixCoroot_swap 1 3] using h13)
  · exact Or.inr (by simpa [matrixCoroot_swap 2 3] using h23)

/-- The standard three-root base of the actual matrix root system. -/
def standardBase : (rootSystem cartan).Base where
  support := simpleSupport
  linearIndepOn_root := simpleRoots_independent
  linearIndepOn_coroot := simpleCoroots_independent
  root_mem_or_neg_mem := roots_signed_span
  coroot_mem_or_neg_mem := coroots_signed_span

end BGG.Examples.Sl4

