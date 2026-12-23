import BGG.Examples.Sl3.JantzenLayerTable

/-! Actual simple characters in the A2 principal integral block. -/
noncomputable section
namespace BGG.Examples.Sl3
open LieAlgebra.IsKilling BGG.Weight BGG.Jantzen.Deformation BGG.Lie.RootTriangular
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra ℂ Algebra) := BGG.enveloping_isNoetherianRing
attribute [local instance] BGG.Verma.lieRingModule BGG.Verma.lieModule
attribute [local instance] BGG.Verma.simpleLieRingModule BGG.Verma.simpleLieModule

/-- The exact simple labels in each actual Verma character. -/
def vermaSimpleLabels (i : Fin 6) : List (Fin 6) :=
  ![[0],[0,1],[0,2],[0,1,2,3],[0,1,2,4],[0,1,2,3,4,5]] i

/-- The complete genuine Verma-character expansion, with actual simple characters. -/
theorem verma_simple_character_expansion {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) :
    BGG.Verma.formalCharacter cartan standardBase (orbitWeight lam i) =
      ((vermaSimpleLabels i).map (fun j => BGG.Verma.simpleFormalCharacter cartan standardBase (orbitWeight lam j))).sum := by
  let hO := BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)
  let C : BGG.characterLattice cartan standardBase :=
    ⟨BGG.formalCharacter cartan (BGG.Verma.Space cartan standardBase (orbitWeight lam i)),
      hO.formalCharacter_mem_characterLattice cartan standardBase⟩
  let D : BGG.characterLattice cartan standardBase :=
    ((vermaSimpleLabels i).map (fun j => BGG.simpleCharacterBasis cartan standardBase (orbitWeight lam j))).sum
  have he : C=D := by
    apply (BGG.simpleCharacterBasis cartan standardBase).repr.injective
    change BGG.characterMultiplicity cartan standardBase hO = _
    simp only [D,map_list_sum,List.map_map,Function.comp_def,Module.Basis.repr_self]
    ext ν
    by_cases hex : ∃ j : Fin 6, ν=orbitWeight lam j
    · obtain ⟨j,rfl⟩ := hex
      change vermaMultiplicity lam i j = _
      rw [vermaMultiplicity_table hlam]
      fin_cases i <;> fin_cases j <;>
        simp [vermaSimpleLabels,sixLength,Finsupp.single_apply,(orbitWeight_injective hlam).eq_iff]
    · have hn : ∀ j : Fin 6, ν ≠ orbitWeight lam j := by simpa only [not_exists] using hex
      rw [verma_characterMultiplicity_eq_zero_off_orbit hlam i ν hn]
      fin_cases i <;> simp [vermaSimpleLabels,Finsupp.single_apply,fun j => (hn j).symm]
  have hv := congrArg (fun c : BGG.characterLattice cartan standardBase => c.val) he
  change BGG.Verma.formalCharacter cartan standardBase (orbitWeight lam i) =
    (BGG.characterLattice cartan standardBase).subtype D at hv
  simp only [D,map_list_sum,List.map_map] at hv
  simpa only [Function.comp_def,Submodule.subtype_apply,BGG.simpleCharacterBasis_val] using hv

/-- Inverting the six actual Verma character expansions gives the actual simple characters. -/
theorem simple_character_table {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) :
    BGG.Verma.simpleFormalCharacter cartan standardBase (orbitWeight lam i) =
      let V := fun j => BGG.Verma.formalCharacter cartan standardBase (orbitWeight lam j)
      ![V 0,V 1-V 0,V 2-V 0,V 3-V 1-V 2+V 0,V 4-V 1-V 2+V 0,
        V 5-V 3-V 4+V 1+V 2-V 0] i := by
  have hs (j : Fin 6) := verma_simple_character_expansion hlam j
  funext ν
  have he (j : Fin 6) := congrFun (hs j) ν
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  have h4 := he 4
  have h5 := he 5
  simp only [vermaSimpleLabels,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Pi.add_apply] at h0 h1 h2 h3 h4 h5
  fin_cases i <;> norm_num [Matrix.cons_val_zero',Matrix.cons_val_succ'] at * <;> omega
/-- Addition of actual negative simple-root weights adds their natural coordinates. -/
theorem negativeSimpleWeight_add (p q a b : ℕ) :
    negativeSimpleWeight (p+a) (q+b) = negativeSimpleWeight p q + negativeSimpleWeight a b := by
  simp only [negativeSimpleWeight,Nat.cast_add,add_smul]
  abel

/-- The actual PBW partition count also detects when a shifted weight lies outside the negative cone. -/
theorem negativePartition_A2_shift (p q a b : ℕ) :
    BGG.Verma.negativePartition cartan standardBase (negativeSimpleWeight p q - negativeSimpleWeight a b) =
      if a≤p ∧ b≤q then min (p-a) (q-b)+1 else 0 := by
  by_cases h : a≤p ∧ b≤q
  · have hw : negativeSimpleWeight p q - negativeSimpleWeight a b = negativeSimpleWeight (p-a) (q-b) := by
      apply sub_eq_iff_eq_add.mpr
      rw [← negativeSimpleWeight_add,Nat.sub_add_cancel h.1,Nat.sub_add_cancel h.2]
    rw [if_pos h,hw,negativePartition_A2]
  · rw [if_neg h,BGG.Verma.negativePartition_eq_card_exponents]
    letI : IsEmpty (BGG.Verma.WeightExponents cartan standardBase
        (negativeSimpleWeight p q - negativeSimpleWeight a b)) := ⟨fun e => by
      have he := e.property
      rw [negativeExponentWeight_coordinates] at he
      have hsum : negativeSimpleWeight (rootExponentEquiv e.val 0 + rootExponentEquiv e.val 2+a)
          (rootExponentEquiv e.val 1 + rootExponentEquiv e.val 2+b) = negativeSimpleWeight p q := by
        rw [negativeSimpleWeight_add,he,sub_add_cancel]
      have hc := (negativeSimpleWeight_eq_iff _ _ _ _).mp hsum
      apply h
      omega⟩
    exact Fintype.card_eq_zero

/-- The shifted actual Verma weight-space dimension, including the outside-cone zero cases. -/
theorem verma_weightCharacter_A2_shift (μ : cartan →ₗ[ℂ] ℂ) (p q a b : ℕ) :
    BGG.weightCharacter (M:=BGG.Verma.Space cartan standardBase (μ+negativeSimpleWeight a b))
      (μ+negativeSimpleWeight p q) = if a≤p ∧ b≤q then min (p-a) (q-b)+1 else 0 := by
  rw [BGG.Verma.character_formula]
  have he : μ+negativeSimpleWeight p q-(μ+negativeSimpleWeight a b) =
      negativeSimpleWeight p q-negativeSimpleWeight a b := by abel
  rw [he,negativePartition_A2_shift]
/-- The actual standard simple-root support is parametrized by its two matrix roots. -/
def simpleIndexEquiv : Fin 2 ≃ standardBase.support where
  toFun := simpleIndex
  invFun j := if j.val=matrixRoot 0 1 (by decide) then 0 else 1
  left_inv i := by fin_cases i <;> simp [simpleIndex,simpleRoots_ne,Ne.symm simpleRoots_ne]
  right_inv j := by
    have hj := j.property
    change j.val ∈ simpleSupport at hj
    simp only [simpleSupport,Finset.mem_insert,Finset.mem_singleton] at hj
    apply Subtype.ext
    rcases hj with hj|hj <;> simp [simpleIndex,hj,simpleRoots_ne,Ne.symm simpleRoots_ne]

/-- In A2 the actual downward root order is exactly the natural two-root cone. -/
theorem weightLE_iff_exists_negativeSimpleWeight (ν μ : cartan →ₗ[ℂ] ℂ) :
    BGG.WeightLE (k:=ℂ) (fun j : standardBase.support => (rootSystem cartan).root j) ν μ ↔
      ∃ p q : ℕ, ν=μ+negativeSimpleWeight p q := by
  have hr0 : (rootSystem cartan).root (simpleIndex 0)=rootWeight 0 1 := rootSystem_matrixRoot 0 1 (by decide)
  have hr1 : (rootSystem cartan).root (simpleIndex 1)=rootWeight 1 2 := rootSystem_matrixRoot 1 2 (by decide)
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c (simpleIndex 0),c (simpleIndex 1),?_⟩
    rw [BGG.Verma.positiveCombination_eq_finite_sum] at hc
    rw [← simpleIndexEquiv.sum_comp (fun j => (c j:ℂ) • (rootSystem cartan).root j)] at hc
    simp only [Fin.sum_univ_two] at hc
    change μ-ν = (c (simpleIndex 0):ℂ) • (rootSystem cartan).root (simpleIndex 0) +
      (c (simpleIndex 1):ℂ) • (rootSystem cartan).root (simpleIndex 1) at hc
    rw [hr0,hr1] at hc
    unfold negativeSimpleWeight
    rw [← hc]
    abel
  · rintro ⟨p,q,rfl⟩
    refine ⟨Finsupp.single (simpleIndex 0) p+Finsupp.single (simpleIndex 1) q,?_⟩
    simp only [map_add,BGG.positiveCombination_single]
    rw [hr0,hr1]
    simp only [negativeSimpleWeight]
    abel

/-- Rho takes value one on each of the actual simple coroots. -/
theorem rho_actual_simple_coroot (j : standardBase.support) :
    BGG.Center.rho cartan standardBase ((rootSystem cartan).coroot j)=1 := by
  have hc : (rootSystem cartan).coroot j=(generatorBasis cartan standardBase).h' j :=
    (Subtype.ext (generatorBasis_h cartan standardBase j)).symm
  rw [hc,BGG.Center.rho_coroot]

/-- The actual antidominant representative of the principal block. -/
def principalWeight : cartan →ₗ[ℂ] ℂ := negativeSimpleWeight 2 2

/-- The displayed principal weight really is regular integral antidominant. -/
theorem principalWeight_regular : RegularAntidominantIntegral cartan standardBase principalWeight := by
  intro j
  refine ⟨1,by omega,?_⟩
  rw [LinearMap.add_apply,rho_actual_simple_coroot]
  have hj := j.property
  change j.val ∈ simpleSupport at hj
  simp only [simpleSupport,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with hj|hj
  all_goals change principalWeight ((rootSystem cartan).coroot j.val)+1 = _
  all_goals rw [hj,rootSystem_coroot_apply,coroot_matrixRoot]
  all_goals norm_num [principalWeight,negativeSimpleWeight,rootWeight_matrixCoroot]

/-- Both shifted actual simple-coroot parameters of the principal weight equal minus one. -/
theorem principalWeight_parameters :
    (principalWeight+BGG.Center.rho cartan standardBase) (matrixCoroot 0 1)=-(1:ℂ) ∧
    (principalWeight+BGG.Center.rho cartan standardBase) (matrixCoroot 1 2)=-(1:ℂ) := by
  have h0 := rho_actual_simple_coroot (simpleIndex 0)
  have h1 := rho_actual_simple_coroot (simpleIndex 1)
  norm_num [simpleIndex,rootSystem_coroot_apply,coroot_matrixRoot] at h0 h1
  constructor <;> norm_num [principalWeight,negativeSimpleWeight,rootWeight_matrixCoroot,h0,h1]

/-- The first negative simple-root coordinate of each principal dot-orbit weight. -/
def principalP (i : Fin 6) : ℕ := ![2,1,2,0,1,0] i

/-- The second negative simple-root coordinate of each principal dot-orbit weight. -/
def principalQ (i : Fin 6) : ℕ := ![2,2,1,1,0,0] i

/-- Exact coordinates of all six actual principal block highest weights, including the zero highest weight. -/
theorem principalOrbitWeight (i : Fin 6) :
    orbitWeight principalWeight i=negativeSimpleWeight (principalP i) (principalQ i) := by
  rw [orbitWeight_coordinates principalWeight 1 1 principalWeight_parameters.1 principalWeight_parameters.2]
  fin_cases i <;> ext h <;>
    norm_num [principalWeight,principalP,principalQ,negativeSimpleWeight,orbitIncrement,simpleWeight] <;> ring

/-- The longest actual principal orbit weight is zero, so this is the block of the trivial highest weight. -/
theorem principalOrbitWeight_longest : orbitWeight principalWeight 5=0 := by
  rw [principalOrbitWeight]
  simp [principalP,principalQ,negativeSimpleWeight]
/-- The six principal simple weight-space dimensions in coordinates below their own highest weights. -/
def principalSimpleWeightTable (i : Fin 6) (p q : ℕ) : ℕ :=
  ![min p q+1,if p≤q then 1 else 0,if q≤p then 1 else 0,
    if p≤q+1 then 1 else 0,if q≤p+1 then 1 else 0,if p=0 ∧ q=0 then 1 else 0] i

/-- Explicit genuine simple characters in the principal A2 block, obtained from actual PBW dimensions. -/
theorem principal_simple_weightCharacter (i : Fin 6) (p q : ℕ) :
    BGG.weightCharacter (M:=BGG.Verma.SimpleQuotient cartan standardBase (orbitWeight principalWeight i))
      (orbitWeight principalWeight i+negativeSimpleWeight p q) = principalSimpleWeightTable i p q := by
  have hV (j : Fin 6) :
      BGG.Verma.formalCharacter cartan standardBase (orbitWeight principalWeight j)
        (orbitWeight principalWeight i+negativeSimpleWeight p q) =
      ((if principalP j≤principalP i+p ∧ principalQ j≤principalQ i+q then
        min (principalP i+p-principalP j) (principalQ i+q-principalQ j)+1 else 0 : ℕ) : ℤ) := by
    rw [principalOrbitWeight j,principalOrbitWeight i,← negativeSimpleWeight_add]
    have hd := congrArg (fun n : ℕ => (n:ℤ))
      (verma_weightCharacter_A2_shift 0 (principalP i+p) (principalQ i+q) (principalP j) (principalQ j))
    change BGG.Verma.formalCharacter cartan standardBase (0+negativeSimpleWeight (principalP j) (principalQ j))
      (0+negativeSimpleWeight (principalP i+p) (principalQ i+q)) = _ at hd
    simpa only [zero_add] using hd
  have hc := congrFun (simple_character_table principalWeight_regular i)
    (orbitWeight principalWeight i+negativeSimpleWeight p q)
  have hl : (BGG.weightCharacter (M:=BGG.Verma.SimpleQuotient cartan standardBase (orbitWeight principalWeight i))
      (orbitWeight principalWeight i+negativeSimpleWeight p q) : ℤ) =
      (principalSimpleWeightTable i p q : ℤ) := by
    fin_cases i
    all_goals norm_num only [Matrix.cons_val_zero',Matrix.cons_val_succ',Pi.add_apply,Pi.sub_apply] at hc
    all_goals simp_rw [hV] at hc
    all_goals change (BGG.weightCharacter (M:=BGG.Verma.SimpleQuotient cartan standardBase _)
      (_+negativeSimpleWeight p q) : ℤ) = _ at hc
    all_goals norm_num [principalP,principalQ,principalSimpleWeightTable] at hc ⊢
    all_goals (try split_ifs at hc ⊢) <;> omega
  exact_mod_cast hl

/-- All weights outside the explicit natural root cone vanish in the actual principal simples. -/
theorem principal_simple_weightCharacter_eq_zero_off_cone (i : Fin 6) (ν : cartan →ₗ[ℂ] ℂ)
    (hν : ¬ ∃ p q : ℕ, ν=orbitWeight principalWeight i+negativeSimpleWeight p q) :
    BGG.weightCharacter (M:=BGG.Verma.SimpleQuotient cartan standardBase (orbitWeight principalWeight i)) ν = 0 := by
  apply BGG.Verma.simple_character_eq_zero_of_not_le
  exact fun h => hν ((weightLE_iff_exists_negativeSimpleWeight _ _).mp h)

/-- Apart from the antidominant Verma simple, every principal simple has weight multiplicities at most one. -/
theorem principal_simple_weightCharacter_le_one (i : Fin 6) (hi : i≠0) (ν : cartan →ₗ[ℂ] ℂ) :
    BGG.weightCharacter (M:=BGG.Verma.SimpleQuotient cartan standardBase (orbitWeight principalWeight i)) ν ≤ 1 := by
  by_cases hν : ∃ p q : ℕ, ν=orbitWeight principalWeight i+negativeSimpleWeight p q
  · obtain ⟨p,q,rfl⟩ := hν
    rw [principal_simple_weightCharacter]
    fin_cases i <;> simp_all [principalSimpleWeightTable] <;> split_ifs <;> omega
  · rw [principal_simple_weightCharacter_eq_zero_off_cone i ν hν]
    omega

/-- Every nonzero actual weight space in the other five principal simple modules is one-dimensional. -/
theorem principal_simple_nonzero_weight_dim (i : Fin 6) (hi : i≠0) (ν : cartan →ₗ[ℂ] ℂ)
    (hν : ∃ v : BGG.Verma.SimpleQuotient cartan standardBase (orbitWeight principalWeight i),
      v≠0 ∧ v ∈ LieModule.weightSpace _ ν) :
    Module.finrank ℂ (LieModule.weightSpace
      (BGG.Verma.SimpleQuotient cartan standardBase (orbitWeight principalWeight i)) ν) = 1 := by
  letI := (BGG.Verma.simpleQuotient_isInCategoryO cartan standardBase
    (orbitWeight principalWeight i)).weightSpace_finite cartan standardBase ν
  obtain ⟨v,hv,hvw⟩ := hν
  have hp : 0 < Module.finrank ℂ (LieModule.weightSpace
      (BGG.Verma.SimpleQuotient cartan standardBase (orbitWeight principalWeight i)) ν) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v,hvw⟩,fun hz => hv (congrArg Subtype.val hz)⟩
  have hb := principal_simple_weightCharacter_le_one i hi ν
  change Module.finrank ℂ (LieModule.weightSpace
    (BGG.Verma.SimpleQuotient cartan standardBase (orbitWeight principalWeight i)) ν) ≤ 1 at hb
  omega
end BGG.Examples.Sl3



