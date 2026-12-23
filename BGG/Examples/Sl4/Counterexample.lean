import BGG.Examples.Sl4.Reflections
import BGG.Verma.BGGNecessity

/-! Humphreys 5.5: an actual sl4 dot-orbit comparison without a Verma embedding. -/
noncomputable section
namespace BGG.Examples.Sl4
open LieAlgebra LieAlgebra.IsKilling BGG.Verma BGG.Lie.RootTriangular
open scoped Classical
set_option maxHeartbeats 2000000

/-- The book's actual highest weight, defined by its rho shift alpha_1. -/
def counterWeight : cartan →ₗ[ℂ] ℂ := simpleRoot 0 - Center.rho cartan standardBase

/-- The lower actual dot-orbit weight, whose rho shift is minus alpha_3. -/
def lowerWeight : cartan →ₗ[ℂ] ℂ := -simpleRoot 2 - Center.rho cartan standardBase

/-- The word s_2 s_3 s_2 s_1 s_2, in the actual matrix Weyl group. -/
def counterWeyl : Weyl := simpleWeyl 1 * simpleWeyl 2 * simpleWeyl 1 * simpleWeyl 0 * simpleWeyl 1

/-- Rho takes value one on each actual standard coroot matrix. -/
theorem rho_simpleCoroot (i : Fin 3) : Center.rho cartan standardBase (simpleCoroot i) = 1 := by
  let a : standardBase.support := ⟨simpleIndex i,by simp [standardBase,simpleSupport]⟩
  have hc : (generatorBasis cartan standardBase).h' a = simpleCoroot i := by
    have hh : (rootSystem cartan).coroot a.val = (generatorBasis cartan standardBase).h' a :=
      (Subtype.ext (generatorBasis_h cartan standardBase a)).symm
    exact hh.symm.trans (coroot_simpleIndex i)
  rw [← hc]
  exact Center.rho_coroot cartan standardBase a

/-- The actual fundamental-weight coordinates are exactly the book's (1,-2,-1). -/
theorem counterWeight_coordinates (i : Fin 3) : counterWeight (simpleCoroot i) = ![1,-2,-1] i := by
  simp only [counterWeight,LinearMap.sub_apply,rho_simpleCoroot,simpleRoot_simpleCoroot]
  fin_cases i <;> norm_num

/-- The stated actual Weyl word sends the shifted source to minus the third simple root. -/
theorem counterWeyl_shift : counterWeyl • (counterWeight + Center.rho cartan standardBase) = -simpleRoot 2 := by
  have h1 : simpleWeyl 1 • rootWeight 0 1 = rootWeight 0 2 := by
    simpa [simpleWeyl,simpleIndex,Equiv.swap_apply_def] using reflection_rootWeight 1 2 0 1 (by decide) (by decide)
  have h2 : simpleWeyl 0 • rootWeight 0 2 = rootWeight 1 2 := by
    simpa [simpleWeyl,simpleIndex,Equiv.swap_apply_def] using reflection_rootWeight 0 1 0 2 (by decide) (by decide)
  have h3 : simpleWeyl 1 • rootWeight 1 2 = rootWeight 2 1 := by
    simpa [simpleWeyl,simpleIndex,Equiv.swap_apply_def] using reflection_rootWeight 1 2 1 2 (by decide) (by decide)
  have h4 : simpleWeyl 2 • rootWeight 2 1 = rootWeight 3 1 := by
    simpa [simpleWeyl,simpleIndex,Equiv.swap_apply_def] using reflection_rootWeight 2 3 2 1 (by decide) (by decide)
  have h5 : simpleWeyl 1 • rootWeight 3 1 = rootWeight 3 2 := by
    simpa [simpleWeyl,simpleIndex,Equiv.swap_apply_def] using reflection_rootWeight 1 2 3 1 (by decide) (by decide)
  simp only [counterWeight,sub_add_cancel,counterWeyl,mul_smul]
  change simpleWeyl 1 • (simpleWeyl 2 • (simpleWeyl 1 • (simpleWeyl 0 • (simpleWeyl 1 • rootWeight 0 1)))) = _
  rw [h1,h2,h3,h4,h5]
  exact rootWeight_swap 2 3

/-- The lower weight is the actual dot translate by the book's Weyl word. -/
theorem counterWeyl_dot : Center.dotAction cartan standardBase counterWeyl.val counterWeight = lowerWeight := by
  change counterWeyl • (counterWeight + Center.rho cartan standardBase) - Center.rho cartan standardBase = _
  rw [counterWeyl_shift]
  rfl

/-- The weight difference is the positive sum alpha_1+alpha_3. -/
theorem counterWeight_sub_lower : counterWeight - lowerWeight = simpleRoot 0 + simpleRoot 2 := by
  unfold counterWeight lowerWeight
  abel

/-- The two actual weights are distinct. -/
theorem lowerWeight_ne_counter : lowerWeight ≠ counterWeight := by
  intro he
  have hh := congrArg (fun f : cartan →ₗ[ℂ] ℂ => f (simpleCoroot 0)) he
  norm_num [lowerWeight,counterWeight,LinearMap.sub_apply,LinearMap.neg_apply,
    rho_simpleCoroot,simpleRoot_simpleCoroot] at hh

/-- The target is below the source in the actual simple-root order. -/
theorem lowerWeight_le_counter :
    WeightLE (k:=ℂ) (fun i : standardBase.support => (rootSystem cartan).root i) lowerWeight counterWeight := by
  let a : standardBase.support := ⟨simpleIndex 0,by simp [standardBase,simpleSupport]⟩
  let c : standardBase.support := ⟨simpleIndex 2,by simp [standardBase,simpleSupport]⟩
  refine ⟨Finsupp.single a 1 + Finsupp.single c 1,?_⟩
  rw [counterWeight_sub_lower,map_add,positiveCombination_single,positiveCombination_single]
  simp only [Nat.cast_one,one_smul,a,c,root_simpleIndex]

/-- The invariant describing reachable shifted roots in the actual Cartan dual. -/
def reachableRegion (ν : cartan →ₗ[ℂ] ℂ) : Prop :=
  ∃ i j : Fin 4, ∃ hij : i ≠ j, ν + Center.rho cartan standardBase = rootWeight i j ∧ j ≤ 1

/-- Positive integral root reflection cannot move the second root index beyond one. -/
theorem reflection_preserves_second_index (i j p q : Fin 4) (hpq : p < q) (hj : j ≤ 1)
    (n : ℕ) (hn : 0 < n) (he : rootWeight i j (matrixCoroot p q) = (n:ℂ)) :
    (Equiv.swap p q) j ≤ 1 := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have heR := congrArg Complex.re he
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
    norm_num [rootWeight_matrixCoroot,Equiv.swap_apply_def] at *
  all_goals first
  | linarith
  | have hz : (0:ℕ) = n := by exact_mod_cast heR
    omega

/-- A genuine directed BGG reflection step preserves the actual reachable region. -/
theorem reachableRegion_step {μ ν : cartan →ₗ[ℂ] ℂ}
    (hs : StrongLinkageStep cartan standardBase μ ν) (hν : reachableRegion ν) : reachableRegion μ := by
  obtain ⟨i,j,hij,hν,hj⟩ := hν
  obtain ⟨a,ha,n,hn,he,hμ⟩ := hs
  obtain ⟨p,q,hpq,rfl⟩ := root_exhaustive a
  have hpq' := (matrixRoot_isPos_iff p q hpq).mp ha
  rw [rootSystem_coroot_apply,coroot_matrixRoot,hν] at he
  have hj' := reflection_preserves_second_index i j p q hpq' hj n hn he
  refine ⟨(Equiv.swap p q) i,(Equiv.swap p q) j,
    fun hh => hij ((Equiv.swap p q).injective hh),?_,hj'⟩
  rw [hμ,rootSystem_matrixRoot]
  have hshift : ν - (n:ℂ) • rootWeight p q + Center.rho cartan standardBase =
      rootWeight i j - (n:ℂ) • rootWeight p q := by rw [← hν]; abel
  rw [hshift,← he,← reflection_rootWeight p q i j hpq hij]
  change rootWeight i j - rootWeight i j (matrixCoroot p q) • rootWeight p q =
    (RootPairing.Equiv.reflection (rootSystem cartan) (matrixRoot p q hpq)) • rootWeight i j
  rw [RootPairing.Equiv.reflection_smul,RootPairing.reflection_apply]
  simp only [rootSystem_matrixRoot,RootPairing.coroot',LinearMap.flip_apply,
    rootSystem_toLinearMap_apply,rootSystem_coroot_apply,coroot_matrixRoot]

/-- The actual source is inside the invariant region. -/
theorem counterWeight_reachableRegion : reachableRegion counterWeight := by
  refine ⟨0,1,by decide,?_,by decide⟩
  simp only [counterWeight,sub_add_cancel]
  rfl

/-- The actual lower dot-orbit weight lies outside that region. -/
theorem lowerWeight_not_reachableRegion : ¬ reachableRegion lowerWeight := by
  rintro ⟨i,j,hij,he,hj⟩
  have hh : rootWeight 3 2 = rootWeight i j := by
    simpa only [lowerWeight,sub_add_cancel,show simpleRoot 2 = rootWeight 2 3 from rfl,
      ← rootWeight_swap] using he
  have hr : matrixRoot 3 2 (by decide) = matrixRoot i j hij := by
    apply (rootSystem cartan).root.injective
    simpa only [rootSystem_matrixRoot] using hh
  have hidx := (matrixRoot_injective _ _ _ _ _ _ hr).2
  subst j
  norm_num at hj

/-- Strict root-order comparison does not imply actual strong linkage. -/
theorem not_strongLinkage_lower_counter : ¬ StrongLinkage cartan standardBase lowerWeight counterWeight := by
  intro h
  apply lowerWeight_not_reachableRegion
  have hall : ∀ μ, StrongLinkage cartan standardBase μ counterWeight → reachableRegion μ := by
    intro μ hh
    induction hh using Relation.ReflTransGen.head_induction_on with
    | refl => exact counterWeight_reachableRegion
    | head hs h ih => exact reachableRegion_step hs ih
  exact hall lowerWeight h

/-- Humphreys 5.5: there is no embedding of the actual lower Verma module in the actual source. -/
theorem not_embeds_lower_counter : ¬ Embeds cartan standardBase lowerWeight counterWeight := by
  rw [embeds_iff_strongLinkage]
  exact not_strongLinkage_lower_counter

/-- The same lower simple label has zero actual composition multiplicity. -/
theorem lower_compositionMultiplicity_zero :
    characterMultiplicity cartan standardBase (isInCategoryO cartan standardBase counterWeight) lowerWeight = 0 := by
  have hn := characterMultiplicity_nonneg cartan standardBase
    (isInCategoryO cartan standardBase counterWeight) lowerWeight
  have hp : ¬ 0 < characterMultiplicity cartan standardBase
      (isInCategoryO cartan standardBase counterWeight) lowerWeight := by
    rw [characterMultiplicity_pos_iff_strongLinkage]
    exact not_strongLinkage_lower_counter
  omega

/-- A packaged actual sl4 counterexample to replacing strong linkage by root-order comparison. -/
theorem actual_counterexample :
    lowerWeight = Center.dotAction cartan standardBase counterWeyl.val counterWeight ∧
    lowerWeight ≠ counterWeight ∧
    WeightLE (k:=ℂ) (fun i : standardBase.support => (rootSystem cartan).root i) lowerWeight counterWeight ∧
    ¬ Embeds cartan standardBase lowerWeight counterWeight :=
  ⟨counterWeyl_dot.symm,lowerWeight_ne_counter,lowerWeight_le_counter,not_embeds_lower_counter⟩

end BGG.Examples.Sl4
