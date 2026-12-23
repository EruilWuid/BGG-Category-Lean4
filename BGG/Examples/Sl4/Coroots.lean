import BGG.Examples.Sl4.Roots

/-! Actual matrix coroots, identified with canonical Killing-theoretic coroots. -/
noncomputable section
namespace BGG.Examples.Sl4
open LieAlgebra LieModule

/-- The actual diagonal coroot matrix E_ii-E_jj. -/
def matrixCoroot (i j : Fin 4) : cartan :=
  ⟨SpecialLinear.singleSubSingle i j 1, by
    intro k l hkl
    simp only [SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply]
    split_ifs <;> grind⟩

/-- Its evaluation by any matrix root is the usual Kronecker-delta pairing. -/
theorem rootWeight_matrixCoroot (i j k l : Fin 4) :
    rootWeight i j (matrixCoroot k l) =
      ((if i = k then 1 else 0) - (if i = l then 1 else 0)) -
      ((if j = k then 1 else 0) - (if j = l then 1 else 0)) := by
  simp [rootWeight, matrixCoroot, SpecialLinear.val_singleSubSingle, Matrix.single_apply,
    eq_comm]

/-- Opposite matrix roots have opposite functionals. -/
theorem rootWeight_swap (i j : Fin 4) : rootWeight j i = -rootWeight i j := by
  ext h
  simp [rootWeight]

/-- A matrix root and its opposite generate a genuine sl2 triple. -/
theorem matrix_isSl2Triple (i j : Fin 4) (hij : i ≠ j) :
    IsSl2Triple (matrixCoroot i j).val (rootVector i j hij) (rootVector j i hij.symm) where
  h_ne_zero := by
    intro he
    have hv := congrArg (fun x : Algebra => x.val i i) he
    simp [matrixCoroot, SpecialLinear.val_singleSubSingle,
      Ne.symm hij] at hv
  lie_e_f := by
    apply Subtype.ext
    simp [rootVector, matrixCoroot, Ring.lie_def]
  lie_h_e_nsmul := by
    rw [cartan_bracket_rootVector, rootWeight_matrixCoroot]
    simp [hij, Ne.symm hij, two_smul, add_smul]
  lie_h_f_nsmul := by
    rw [cartan_bracket_rootVector, rootWeight_matrixCoroot]
    simp [hij, Ne.symm hij, two_smul, sub_eq_neg_add, add_smul]

/-- The canonical coroot of the actual root is the explicit diagonal matrix. -/
theorem coroot_matrixRoot (i j : Fin 4) (hij : i ≠ j) :
    IsKilling.coroot (matrixRoot i j hij).val = matrixCoroot i j := by
  apply Subtype.ext
  symm
  apply IsSl2Triple.h_eq_coroot (matrixWeight_isNonZero i j hij)
    (matrix_isSl2Triple i j hij) (rootVector_mem_rootSpace i j hij)
  change rootVector j i hij.symm ∈ rootSpace cartan (-(rootWeight i j : cartan → ℂ))
  rw [← LinearMap.coe_neg, ← rootWeight_swap]
  exact rootVector_mem_rootSpace j i hij.symm

/-- The three standard simple coroot matrices coincide with the canonical coroots. -/
theorem simpleCoroot_eq (i : Fin 3) :
    simpleCoroot i = ![matrixCoroot 0 1, matrixCoroot 1 2, matrixCoroot 2 3] i := by
  fin_cases i <;> apply Subtype.ext <;> apply Subtype.ext <;> ext k l <;>
    fin_cases k <;> fin_cases l <;>
      norm_num [simpleCoroot, matrixCoroot, diagonal, SpecialLinear.val_singleSubSingle,
        Matrix.single_apply, Matrix.diagonal_apply]

/-- Matrix coroots add along composable pairs of indices. -/
theorem matrixCoroot_add (i j k : Fin 4) :
    matrixCoroot i j + matrixCoroot j k = matrixCoroot i k := by
  apply Subtype.ext
  exact SpecialLinear.singleSubSingle_add_singleSubSingle i j k 1

/-- Reversing the indices negates the actual coroot. -/
theorem matrixCoroot_swap (i j : Fin 4) : matrixCoroot j i = -matrixCoroot i j := by
  apply Subtype.ext
  apply Subtype.ext
  simp [matrixCoroot, SpecialLinear.val_singleSubSingle]

/-- The root-system embedding agrees with the proved matrix root functional. -/
theorem rootSystem_matrixRoot (i j : Fin 4) (hij : i ≠ j) :
    (IsKilling.rootSystem cartan).root (matrixRoot i j hij) = rootWeight i j := by
  ext h
  rfl

end BGG.Examples.Sl4



