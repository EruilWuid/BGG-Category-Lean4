import BGG.Examples.Sl3.Bruhat
import BGG.Jantzen.ActualCharacterSum

/-! The actual positive walls and six Jantzen character sums for the matrix Lie algebra sl3. -/
noncomputable section
namespace BGG.Examples.Sl3
open LieAlgebra.IsKilling BGG.Weight BGG.Jantzen.Deformation
open scoped Classical
set_option maxHeartbeats 1000000

/-- Heights of the six genuine matrix roots in the proved standard base. -/
theorem matrixRoot_height (i j : Fin 3) (hij : i ≠ j) :
    standardBase.height (matrixRoot i j hij) = (j.val : ℤ) - (i.val : ℤ) := by
  have h01 : standardBase.height (matrixRoot 0 1 (by decide)) = 1 :=
    standardBase.height_one_of_mem_support (by simp [standardBase, simpleSupport])
  have h12 : standardBase.height (matrixRoot 1 2 (by decide)) = 1 :=
    standardBase.height_one_of_mem_support (by simp [standardBase, simpleSupport])
  have h02 : standardBase.height (matrixRoot 0 2 (by decide)) = 2 := by
    have hr : (rootSystem cartan).root (matrixRoot 0 2 (by decide)) =
        (rootSystem cartan).root (matrixRoot 0 1 (by decide)) +
          (rootSystem cartan).root (matrixRoot 1 2 (by decide)) := by
      ext h
      change rootWeight 0 2 h = rootWeight 0 1 h + rootWeight 1 2 h
      simp [rootWeight]
    rw [standardBase.height_add hr, h01, h12]
    norm_num
  have hswap (k l : Fin 3) (hkl : k ≠ l) :
      standardBase.height (matrixRoot l k hkl.symm) = -standardBase.height (matrixRoot k l hkl) := by
    have h := standardBase.height_reflectionPerm_self (matrixRoot k l hkl)
    change standardBase.height ((rootSystem cartan).reflectionPerm (matrixRoot k l hkl) (matrixRoot k l hkl)) = _ at h
    have he : (rootSystem cartan).reflectionPerm (matrixRoot k l hkl) (matrixRoot k l hkl) = matrixRoot l k hkl.symm := by
      apply (rootSystem cartan).root.injective
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
      simpa only [rootSystem_matrixRoot] using (rootWeight_swap k l).symm
    rwa [he] at h
  have h10 := hswap 0 1 (by decide)
  have h20 := hswap 0 2 (by decide)
  have h21 := hswap 1 2 (by decide)
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals norm_num [h01, h12, h02] at h10 h20 h21 ⊢
  all_goals assumption

/-- Positivity of an actual matrix root is the increasing order of its two indices. -/
theorem matrixRoot_isPos_iff (i j : Fin 3) (hij : i ≠ j) :
    standardBase.IsPos (matrixRoot i j hij) ↔ i < j := by
  rw [RootPairing.Base.isPos_iff, matrixRoot_height]
  simp only [Fin.lt_def]
  omega

/-- The three positive roots, as elements of the actual positive-root type. -/
def positiveRootIndex (r : Fin 3) : {a : cartan.root // standardBase.IsPos a} :=
  ![⟨matrixRoot 0 1 (by decide), (matrixRoot_isPos_iff _ _ _).mpr (by decide)⟩,
    ⟨matrixRoot 1 2 (by decide), (matrixRoot_isPos_iff _ _ _).mpr (by decide)⟩,
    ⟨matrixRoot 0 2 (by decide), (matrixRoot_isPos_iff _ _ _).mpr (by decide)⟩] r

/-- The displayed roots are distinct as actual root indices. -/
theorem positiveRootIndex_injective : Function.Injective positiveRootIndex := by
  intro r s he
  have h := congrArg Subtype.val he
  fin_cases r <;> fin_cases s <;> norm_num [positiveRootIndex, matrixRoot_eq_iff] at *

/-- Every actual positive root is displayed. -/
theorem positiveRootIndex_surjective : Function.Surjective positiveRootIndex := by
  rintro ⟨a, ha⟩
  obtain ⟨i,j,hij,rfl⟩ := root_exhaustive a
  have hlt := (matrixRoot_isPos_iff i j hij).mp ha
  fin_cases i <;> fin_cases j <;> norm_num at hlt
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩

/-- A genuine equivalence between three indices and the actual positive roots. -/
def positiveRootEquiv : Fin 3 ≃ {a : cartan.root // standardBase.IsPos a} :=
  Equiv.ofBijective positiveRootIndex ⟨positiveRootIndex_injective, positiveRootIndex_surjective⟩

/-- The actual Weyl reflection attached to a displayed positive root. -/
def positiveReflection (r : Fin 3) : Weyl :=
  RootPairing.weylGroup.ofIdx (rootSystem cartan) (positiveRootIndex r).val

/-- The three actual root reflections are s, t, and sts. -/
theorem positiveReflection_eq (r : Fin 3) :
    positiveReflection r = ![weylElement 1, weylElement 2, weylElement 5] r := by
  fin_cases r
  · rfl
  · rfl
  · apply weyl_ext
    intro a
    have ha : a.val = matrixRoot 0 1 (by decide) ∨ a.val = matrixRoot 1 2 (by decide) := by
      simpa [standardBase, simpleSupport] using a.property
    rcases ha with ha | ha
    all_goals rw [ha]
    all_goals norm_num [positiveReflection, positiveRootIndex, weylElement, simpleWeyl,
      map_mul, Equiv.Perm.mul_apply, reflection_matrixRoot, reflection_index_matrixRoot, Equiv.swap_apply_def]

/-- Left reflection on the actual six-element enumeration. -/
def reflectionLeftIndex (r : Fin 3) (i : Fin 6) : Fin 6 :=
  ![simpleLeftIndex 0 i, simpleLeftIndex 1 i,
    simpleLeftIndex 0 (simpleLeftIndex 1 (simpleLeftIndex 0 i))] r

/-- The displayed index operation equals multiplication in the actual Weyl group. -/
theorem positiveReflection_mul_element (r : Fin 3) (i : Fin 6) :
    positiveReflection r * weylElement i = weylElement (reflectionLeftIndex r i) := by
  rw [positiveReflection_eq]
  fin_cases r
  · exact simpleWeyl_mul_element 0 i
  · exact simpleWeyl_mul_element 1 i
  · change (simpleWeyl 0 * simpleWeyl 1 * simpleWeyl 0) * weylElement i = _
    rw [mul_assoc, simpleWeyl_mul_element, mul_assoc, simpleWeyl_mul_element, simpleWeyl_mul_element]
    rfl

/-- Positive integral walls on the actual dot orbit are exactly left reflection descents. -/
theorem positiveWall_iff_descent {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) (r : Fin 3) :
    (∃ n : ℕ, 0 < n ∧ (orbitWeight lam i + BGG.Center.rho cartan standardBase)
      ((rootSystem cartan).coroot (positiveRootIndex r).val) = (n : ℂ)) ↔
        sixLength (reflectionLeftIndex r i) < sixLength i := by
  rw [orbitWeight, weylDot_positive_coroot_iff cartan standardBase hlam,
    ← weylLength_reflection_mul_lt_iff cartan standardBase _ _ (positiveRootIndex r).property]
  change weylLength cartan standardBase (positiveReflection r * weylElement i) < _ ↔ _
  rw [positiveReflection_mul_element, weylLength_element, weylLength_element]

/-- The finite descent set is equivalent to the actual positive-wall type. -/
def positiveWallEquiv {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) :
    {r : Fin 3 // sixLength (reflectionLeftIndex r i) < sixLength i} ≃
      PositiveWall cartan standardBase (orbitWeight lam i) :=
  Equiv.subtypeEquiv positiveRootEquiv (fun r => (positiveWall_iff_descent hlam i r).symm)

/-- The wall's reflected highest weight is precisely the displayed actual orbit weight. -/
theorem wallReflectedWeight_index {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6)
    (r : {r : Fin 3 // sixLength (reflectionLeftIndex r i) < sixLength i}) :
    wallReflectedWeight cartan standardBase (orbitWeight lam i) (positiveWallEquiv hlam i r) =
      orbitWeight lam (reflectionLeftIndex r.val i) := by
  change BGG.Center.dotAction cartan standardBase (positiveReflection r.val).val
    (BGG.Center.dotAction cartan standardBase (weylElement i).val lam) = _
  rw [← BGG.Center.dotAction_mul]
  change BGG.Center.dotAction cartan standardBase (positiveReflection r.val * weylElement i).val lam = _
  rw [positiveReflection_mul_element]
  rfl

/-- The six explicit right-hand sides, in the order e,s,t,st,ts,sts. -/
def wallSumTable {A : Type*} [AddCommMonoid A] (f : Fin 6 → A) (i : Fin 6) : A :=
  ![0, f 0, f 0, f 1 + f 2, f 1 + f 2, f 0 + f 3 + f 4] i

/-- Evaluating all actual reflection descents gives the six displayed rows. -/
theorem sum_reflectionDescents {A : Type*} [AddCommMonoid A] (f : Fin 6 → A) (i : Fin 6) :
    (∑ r : {r : Fin 3 // sixLength (reflectionLeftIndex r i) < sixLength i},
      f (reflectionLeftIndex r.val i)) = wallSumTable f i := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun r : Fin 3 =>
    sixLength (reflectionLeftIndex r i) < sixLength i)) (by simp)
      (fun r : Fin 3 => f (reflectionLeftIndex r i))]
  rw [Finset.sum_filter]
  fin_cases i <;> simp [Fin.sum_univ_succ, reflectionLeftIndex, simpleLeftIndex, sixLength,
    wallSumTable, add_comm, add_left_comm, add_assoc]

/-- The genuine positive-wall character sum is the displayed six-row table. -/
theorem positiveWall_character_table {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) :
    (∑ a : PositiveWall cartan standardBase (orbitWeight lam i),
      BGG.Verma.formalCharacter cartan standardBase
        (wallReflectedWeight cartan standardBase (orbitWeight lam i) a)) =
      wallSumTable (fun j => BGG.Verma.formalCharacter cartan standardBase (orbitWeight lam j)) i := by
  rw [← (positiveWallEquiv hlam i).sum_comp (fun a =>
    BGG.Verma.formalCharacter cartan standardBase
      (wallReflectedWeight cartan standardBase (orbitWeight lam i) a))]
  simp_rw [wallReflectedWeight_index]
  exact sum_reflectionDescents
    (fun j => BGG.Verma.formalCharacter cartan standardBase (orbitWeight lam j)) i

/-- Six actual Jantzen sums, with a positive global bound and the concrete Verma-character right-hand side. -/
theorem actual_jantzen_character_table {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) :
    ∃ N : ℕ, 0 < N ∧
      (∀ n, N ≤ n → reducedFiltration cartan standardBase (orbitWeight lam i) n = ⊥) ∧
      (∑ n ∈ Finset.range N, BGG.formalCharacter cartan
        (reducedFiltration cartan standardBase (orbitWeight lam i) (n+1))) =
        wallSumTable (fun j => BGG.Verma.formalCharacter cartan standardBase (orbitWeight lam j)) i := by
  obtain ⟨N,hN,hterm,hsum⟩ := actual_character_sum cartan standardBase (orbitWeight lam i)
  exact ⟨N,hN,hterm,hsum.trans (positiveWall_character_table hlam i)⟩

end BGG.Examples.Sl3