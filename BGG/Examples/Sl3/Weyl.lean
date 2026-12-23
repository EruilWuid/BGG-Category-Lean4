import BGG.Examples.Sl3.Base

/-! Actual simple reflections of sl3 and their finite Weyl group. -/
noncomputable section
namespace BGG.Examples.Sl3
open LieAlgebra LieAlgebra.IsKilling BGG.Weight
open scoped Classical
set_option maxHeartbeats 1000000

/-- The genuine Weyl group of the actual matrix root system. -/
abbrev Weyl := (rootSystem cartan).weylGroup

/-- The two genuine simple reflections. -/
def simpleWeyl (i : Fin 2) : Weyl :=
  if i = 0 then RootPairing.weylGroup.ofIdx (rootSystem cartan) (matrixRoot 0 1 (by decide))
  else RootPairing.weylGroup.ofIdx (rootSystem cartan) (matrixRoot 1 2 (by decide))

/-- A root reflection acts by swapping the corresponding matrix indices. -/
theorem reflection_matrixRoot (i j k l : Fin 3) (hij : i ≠ j) (hkl : k ≠ l) :
    (rootSystem cartan).weylGroupToPerm
      (RootPairing.weylGroup.ofIdx (rootSystem cartan) (matrixRoot i j hij))
      (matrixRoot k l hkl) =
    matrixRoot ((Equiv.swap i j) k) ((Equiv.swap i j) l)
      (fun he => hkl ((Equiv.swap i j).injective he)) := by
  apply (rootSystem cartan).root.injective
  change (rootSystem cartan).root ((rootSystem cartan).reflectionPerm _ _) = _
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root]
  simp only [rootSystem_matrixRoot, rootSystem_pairing_apply, coroot_matrixRoot]
  ext h
  change rootWeight k l h - rootWeight k l (matrixCoroot i j) * rootWeight i j h = _
  rw [rootWeight_matrixCoroot]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [rootWeight, Equiv.swap_apply_def] <;> ring

/-- The same reflection formula in the underlying root-automorphism interface. -/
theorem reflection_index_matrixRoot (i j k l : Fin 3) (hij : i ≠ j) (hkl : k ≠ l) :
    (RootPairing.weylGroup.ofIdx (rootSystem cartan) (matrixRoot i j hij)).val.toHom.indexEquiv
      (matrixRoot k l hkl) =
    matrixRoot ((Equiv.swap i j) k) ((Equiv.swap i j) l)
      (fun he => hkl ((Equiv.swap i j).injective he)) :=
  reflection_matrixRoot i j k l hij hkl
/-- Equality on the two actual simple roots determines a Weyl element. -/
theorem weyl_ext {u v : Weyl}
    (h : ∀ a : standardBase.support,
      (rootSystem cartan).weylGroupToPerm u a.val =
      (rootSystem cartan).weylGroupToPerm v a.val) : u = v := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective (rootSystem cartan)
  apply LinearEquiv.toLinearMap_injective
  apply standardBase.toWeightBasis.ext
  intro a
  simp only [RootPairing.Base.toWeightBasis_apply]
  change u • (rootSystem cartan).root a.val = v • (rootSystem cartan).root a.val
  exact (RootPairing.weylGroup_apply_root (rootSystem cartan) u a.val).trans
    ((congrArg (rootSystem cartan).root (h a)).trans
      (RootPairing.weylGroup_apply_root (rootSystem cartan) v a.val).symm)

/-- Each actual simple reflection is its own inverse. -/
theorem simpleWeyl_inv (i : Fin 2) : (simpleWeyl i)⁻¹ = simpleWeyl i := by
  fin_cases i <;> apply Subtype.ext
  all_goals exact RootPairing.Equiv.reflection_inv (rootSystem cartan) _

/-- Each actual simple reflection is an involution. -/
theorem simpleWeyl_mul_self (i : Fin 2) : simpleWeyl i * simpleWeyl i = 1 := by
  simpa only [simpleWeyl_inv] using inv_mul_cancel (simpleWeyl i)

/-- The braid relation is proved from the actual matrix-root permutation action. -/
theorem simpleWeyl_braid :
    simpleWeyl 0 * simpleWeyl 1 * simpleWeyl 0 =
      simpleWeyl 1 * simpleWeyl 0 * simpleWeyl 1 := by
  apply weyl_ext
  intro a
  have ha : a.val = matrixRoot 0 1 (by decide) ∨ a.val = matrixRoot 1 2 (by decide) := by
    simpa [standardBase, simpleSupport] using a.property
  rcases ha with ha | ha
  all_goals rw [ha]
  all_goals norm_num [map_mul, Equiv.Perm.mul_apply, simpleWeyl,
    reflection_matrixRoot, reflection_index_matrixRoot, Equiv.swap_apply_def]

/-- The six candidate elements, all defined in the genuine Weyl group. -/
def weylElement (i : Fin 6) : Weyl :=
  ![1, simpleWeyl 0, simpleWeyl 1, simpleWeyl 0 * simpleWeyl 1,
    simpleWeyl 1 * simpleWeyl 0, simpleWeyl 0 * simpleWeyl 1 * simpleWeyl 0] i

/-- Left multiplication of the six words by a simple reflection. -/
def simpleLeftIndex (i : Fin 2) (j : Fin 6) : Fin 6 :=
  if i = 0 then ![1, 0, 3, 2, 5, 4] j else ![2, 4, 0, 5, 1, 3] j

/-- The finite multiplication table follows from proved matrix relations. -/
theorem simpleWeyl_mul_element (i : Fin 2) (j : Fin 6) :
    simpleWeyl i * weylElement j = weylElement (simpleLeftIndex i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [weylElement, simpleLeftIndex, ← mul_assoc, simpleWeyl_mul_self]
  · exact simpleWeyl_braid.symm
  · rw [← simpleWeyl_braid, mul_assoc (simpleWeyl 0 * simpleWeyl 1),
      simpleWeyl_mul_self, mul_one]

/-- Every actual simple generator is one of the two displayed reflections. -/
theorem weylSimple_cases (a : standardBase.support) :
    weylSimple cartan standardBase a = simpleWeyl 0 ∨
    weylSimple cartan standardBase a = simpleWeyl 1 := by
  have ha : a.val = matrixRoot 0 1 (by decide) ∨ a.val = matrixRoot 1 2 (by decide) := by
    simpa [standardBase, simpleSupport] using a.property
  rcases ha with ha | ha
  · exact Or.inl (by simp [weylSimple, simpleWeyl, ha])
  · exact Or.inr (by simp [weylSimple, simpleWeyl, ha])

/-- The six displayed elements exhaust the genuine Weyl group. -/
theorem weylElement_surjective : Function.Surjective weylElement := by
  intro w
  obtain ⟨a, rfl⟩ := weylWord_surjective cartan standardBase w
  induction a with
  | nil => exact ⟨0, rfl⟩
  | cons b a ih =>
    obtain ⟨j, hj⟩ := ih
    rw [weylWord_cons, ← hj]
    rcases weylSimple_cases b with hb | hb
    · rw [hb]
      exact ⟨simpleLeftIndex 0 j, (simpleWeyl_mul_element 0 j).symm⟩
    · rw [hb]
      exact ⟨simpleLeftIndex 1 j, (simpleWeyl_mul_element 1 j).symm⟩

/-- Equality of actual matrix roots is equality of their ordered indices. -/
theorem matrixRoot_eq_iff (i j k l : Fin 3) (hij : i ≠ j) (hkl : k ≠ l) :
    matrixRoot i j hij = matrixRoot k l hkl ↔ i = k ∧ j = l := by
  constructor
  · exact matrixRoot_injective i j k l hij hkl
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The six actual elements are pairwise distinct, as detected on the actual simple roots. -/
theorem weylElement_injective : Function.Injective weylElement := by
  intro i j he
  have h1 := congrArg (fun w : Weyl => (rootSystem cartan).weylGroupToPerm w
    (matrixRoot 0 1 (by decide))) he
  have h2 := congrArg (fun w : Weyl => (rootSystem cartan).weylGroupToPerm w
    (matrixRoot 1 2 (by decide))) he
  fin_cases i <;> fin_cases j <;>
    norm_num [weylElement, simpleWeyl, map_mul, Equiv.Perm.mul_apply,
      reflection_matrixRoot, reflection_index_matrixRoot, matrixRoot_eq_iff, Equiv.swap_apply_def] at *

/-- An actual equivalence from six indices to the genuine Weyl group. -/
def weylEquivSix : Fin 6 ≃ Weyl :=
  Equiv.ofBijective weylElement ⟨weylElement_injective, weylElement_surjective⟩

/-- The actual matrix Weyl group has order six. -/
theorem natCard_weyl : Nat.card Weyl = 6 := by
  rw [← Nat.card_congr weylEquivSix]
  simp

end BGG.Examples.Sl3





