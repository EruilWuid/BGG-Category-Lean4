import BGG.Examples.TypeD4.WordActions

/-! Explicit primitive vectors in the quotient by the central lowering submodule. -/

noncomputable section

namespace BGG.Examples.TypeD4.Diagram

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  {Δ : (rootSystem H).Base} (d : BGG.Examples.TypeD4.Diagram H Δ)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ι" => UniversalEnvelopingAlgebra.ι K
local notation "VM" => Verma.Space H Δ d.highestWeight
local notation "P" => d.centralVermaRange
local notation "Q" => VM ⧸ P

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

/-- The three words with one outer generator to the right of the central generator. -/
def tripleVector (i : Fin 3) : VM :=
  d.wordVector (![([2,3,0,1] : List (Fin 4)),[1,3,0,2],[1,2,0,3]] i)

def tripleWeight : H →ₗ[K] K :=
  d.highestWeight-d.simpleRoot 0-d.simpleRoot 1-d.simpleRoot 2-d.simpleRoot 3

theorem wordDegree_coroot (j : Fin 4) (w : List (Fin 4)) :
    d.wordDegree w (d.coroot j) = -(w.map (fun i => (entry i j : K))).sum := by
  have h : (w.map d.simpleRoot).sum (d.coroot j) = (w.map (fun i => (entry i j : K))).sum := by
    induction w with
    | nil => simp only [List.map_nil,List.sum_nil,LinearMap.zero_apply]
    | cons i w ih =>
      simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,d.simpleRoot_coroot,ih]
  exact congrArg Neg.neg h

theorem cartan_tripleVector (h : H) (i : Fin 3) :
    ι (h:L) • d.tripleVector i = d.tripleWeight h • d.tripleVector i := by
  unfold tripleVector
  rw [d.cartan_wordVector]
  congr 1
  fin_cases i <;>
    simp [wordDegree,tripleWeight,LinearMap.sub_apply,LinearMap.add_apply] <;> ring

theorem outer_wordVector_rotate :
    d.wordVector [2,3,1] = d.wordVector [1,2,3] := by
  have h₁ := d.lower_commute_outer (i:=3) (j:=1) (by decide) (by decide) (by decide)
  have h₂ := d.lower_commute_outer (i:=2) (j:=1) (by decide) (by decide) (by decide)
  simp only [wordVector,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [h₁.eq,← mul_assoc,h₂.eq,mul_assoc]

theorem outer_wordVector_swap :
    d.wordVector [1,3,2] = d.wordVector [1,2,3] := by
  have h := d.lower_commute_outer (i:=3) (j:=2) (by decide) (by decide) (by decide)
  simp only [wordVector,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,h.eq]

/-- The central raising operator has the same value on all three vectors. -/
theorem raise_zero_tripleVector (i : Fin 3) :
    d.raise 0 • d.tripleVector i = d.wordVector [1,2,3] := by
  fin_cases i <;>
    norm_num [tripleVector,raise_wordVector_cons_other,raise_wordVector_cons_same,
      raise_wordVector_nil,wordDegree_coroot,highestWeight_coroot,entry,← wordVector_cons,
      outer_wordVector_rotate,outer_wordVector_swap]

/-- Each outer raising operator maps the three vectors into the central lowering submodule. -/
theorem raise_outer_tripleVector (j : Fin 4) (hj : j≠0) (i : Fin 3) :
    d.raise j • d.tripleVector i ∈ P := by
  fin_cases j
  · exact (hj rfl).elim
  all_goals
    fin_cases i <;>
      norm_num [tripleVector,raise_wordVector_cons_other,raise_wordVector_cons_same,
        raise_wordVector_nil,wordDegree_coroot,highestWeight_coroot,entry,← wordVector_cons] <;>
      first
      | exact (P).zero_mem
      | exact d.wordVector_ending_central_mem [2,3]
      | exact d.wordVector_ending_central_mem [1,3]
      | exact d.wordVector_ending_central_mem [1,2]

/-- Differences of the three words give primitive vectors in the actual quotient. -/
theorem tripleDifference_isHighest (i j : Fin 3) :
    HighestWeightQuotient.IsHighestWeight H (nPos H Δ) d.tripleWeight
      ((P).mkQ (d.tripleVector i-d.tripleVector j)) := by
  let x := (P).mkQ (d.tripleVector i-d.tripleVector j)
  constructor
  · intro a
    letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := Q)
    letI := lieModuleOfEnveloping (k := K) (g := L) (M := Q)
    change ⁅(a:L),x⁆ = 0
    apply lie_eq_zero_of_mem_lieSpan_generators (generatorBasis H Δ).e x _ a.property
    intro j'
    obtain ⟨k,rfl⟩ := d.index.surjective j'
    change d.raise k • (P).mkQ (d.tripleVector i-d.tripleVector j) = 0
    rw [← map_smul,smul_sub]
    apply (Submodule.Quotient.mk_eq_zero P).mpr
    by_cases h : k=0
    · subst k
      rw [d.raise_zero_tripleVector,d.raise_zero_tripleVector,sub_self]
      exact (P).zero_mem
    · exact (P).sub_mem (d.raise_outer_tripleVector k h i) (d.raise_outer_tripleVector k h j)
  · intro h
    change ι (h:L) • (P).mkQ (d.tripleVector i-d.tripleVector j) = _
    rw [← map_smul,smul_sub,d.cartan_tripleVector,d.cartan_tripleVector,← smul_sub]
    exact ((P).mkQ.restrictScalars K).map_smul _ _

end BGG.Examples.TypeD4.Diagram