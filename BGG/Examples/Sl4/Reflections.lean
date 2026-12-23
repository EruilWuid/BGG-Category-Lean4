import BGG.Examples.Sl4.Base

noncomputable section
namespace BGG.Examples.Sl4
open LieAlgebra LieAlgebra.IsKilling
open scoped Classical
set_option maxHeartbeats 2000000

/-- The genuine Weyl group of the actual matrix Cartan. -/
abbrev Weyl := (rootSystem cartan).weylGroup

/-- The three adjacent actual root reflections. -/
def simpleWeyl (i : Fin 3) : Weyl := RootPairing.weylGroup.ofIdx (rootSystem cartan) (simpleIndex i)

/-- An actual root reflection swaps the two corresponding matrix indices. -/
theorem reflection_matrixRoot (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l) :
    (rootSystem cartan).weylGroupToPerm
      (RootPairing.weylGroup.ofIdx (rootSystem cartan) (matrixRoot i j hij))
      (matrixRoot k l hkl) =
    matrixRoot ((Equiv.swap i j) k) ((Equiv.swap i j) l)
      (fun he => hkl ((Equiv.swap i j).injective he)) := by
  apply (rootSystem cartan).root.injective
  change (rootSystem cartan).root ((rootSystem cartan).reflectionPerm _ _) = _
  rw [RootPairing.root_reflectionPerm,RootPairing.reflection_apply_root]
  simp only [rootSystem_matrixRoot,rootSystem_pairing_apply,coroot_matrixRoot]
  ext h
  change rootWeight k l h - rootWeight k l (matrixCoroot i j) * rootWeight i j h = _
  rw [rootWeight_matrixCoroot]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [rootWeight,Equiv.swap_apply_def] <;> ring

/-- The same actual reflection identity on ordinary root functionals. -/
theorem reflection_rootWeight (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l) :
    (RootPairing.weylGroup.ofIdx (rootSystem cartan) (matrixRoot i j hij)) • rootWeight k l =
      rootWeight ((Equiv.swap i j) k) ((Equiv.swap i j) l) := by
  rw [← rootSystem_matrixRoot k l hkl,RootPairing.weylGroup_apply_root,
    reflection_matrixRoot,rootSystem_matrixRoot]

/-- The heights of all twelve actual roots in the matrix base. -/
theorem matrixRoot_height (i j : Fin 4) (hij : i ≠ j) :
    standardBase.height (matrixRoot i j hij) = (j.val : ℤ) - (i.val : ℤ) := by
  have hs (i : Fin 3) : standardBase.height (simpleIndex i) = 1 :=
    standardBase.height_one_of_mem_support (by simp [standardBase,simpleSupport])
  have h01 : standardBase.height (matrixRoot 0 1 (by decide)) = 1 := hs 0
  have h12 : standardBase.height (matrixRoot 1 2 (by decide)) = 1 := hs 1
  have h23 : standardBase.height (matrixRoot 2 3 (by decide)) = 1 := hs 2
  have hadd (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      standardBase.height (matrixRoot i k hik) =
        standardBase.height (matrixRoot i j hij) + standardBase.height (matrixRoot j k hjk) := by
    apply standardBase.height_add
    simp only [rootSystem_matrixRoot]
    exact (rootWeight_add i j k).symm
  have h02 : standardBase.height (matrixRoot 0 2 (by decide)) = 2 := by
    rw [hadd 0 1 2 (by decide) (by decide) (by decide),h01,h12]
    norm_num
  have h13 : standardBase.height (matrixRoot 1 3 (by decide)) = 2 := by
    rw [hadd 1 2 3 (by decide) (by decide) (by decide),h12,h23]
    norm_num
  have h03 : standardBase.height (matrixRoot 0 3 (by decide)) = 3 := by
    rw [hadd 0 2 3 (by decide) (by decide) (by decide),h02,h23]
    norm_num
  have hswap (k l : Fin 4) (hkl : k ≠ l) :
      standardBase.height (matrixRoot l k hkl.symm) = -standardBase.height (matrixRoot k l hkl) := by
    have h := standardBase.height_reflectionPerm_self (matrixRoot k l hkl)
    change standardBase.height ((rootSystem cartan).reflectionPerm (matrixRoot k l hkl)
      (matrixRoot k l hkl)) = _ at h
    have he : (rootSystem cartan).reflectionPerm (matrixRoot k l hkl) (matrixRoot k l hkl) =
        matrixRoot l k hkl.symm := by
      apply (rootSystem cartan).root.injective
      rw [RootPairing.root_reflectionPerm,RootPairing.reflection_apply_self]
      simpa only [rootSystem_matrixRoot] using (rootWeight_swap k l).symm
    rwa [he] at h
  have h10 := hswap 0 1 (by decide)
  have h20 := hswap 0 2 (by decide)
  have h30 := hswap 0 3 (by decide)
  have h21 := hswap 1 2 (by decide)
  have h31 := hswap 1 3 (by decide)
  have h32 := hswap 2 3 (by decide)
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals norm_num [h01,h12,h23,h02,h13,h03] at h10 h20 h30 h21 h31 h32 ⊢
  all_goals assumption

/-- A genuine matrix root is positive exactly when its row index precedes its column index. -/
theorem matrixRoot_isPos_iff (i j : Fin 4) (hij : i ≠ j) :
    standardBase.IsPos (matrixRoot i j hij) ↔ i < j := by
  rw [RootPairing.Base.isPos_iff,matrixRoot_height]
  simp only [Fin.lt_def]
  omega

end BGG.Examples.Sl4
