import BGG.Examples.Sl3.Partition


/-! Explicit root coordinates on the six actual regular antidominant dot-orbit weights. -/
noncomputable section
namespace BGG.Examples.Sl3
open LieAlgebra.IsKilling BGG.Weight BGG.Lie.RootTriangular
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local instance] BGG.Verma.lieRingModule BGG.Verma.lieModule

/-- Two simple-root coordinates as an actual Cartan functional. -/
def simpleWeight (x y : ℂ) : cartan →ₗ[ℂ] ℂ := x • rootWeight 0 1 + y • rootWeight 1 2

/-- The actual first simple reflection on an arbitrary weight. -/
theorem dot_simple_zero (μ : cartan →ₗ[ℂ] ℂ) :
    BGG.Center.dotAction cartan standardBase (simpleWeyl 0).val μ =
      μ - (μ + BGG.Center.rho cartan standardBase) (matrixCoroot 0 1) • rootWeight 0 1 := by
  exact (BGG.Verma.rootDotWeight_eq cartan standardBase (matrixRoot 0 1 (by decide)) μ).trans
    (by rw [rootSystem_coroot_apply,coroot_matrixRoot,rootSystem_matrixRoot])

/-- The actual second simple reflection on an arbitrary weight. -/
theorem dot_simple_one (μ : cartan →ₗ[ℂ] ℂ) :
    BGG.Center.dotAction cartan standardBase (simpleWeyl 1).val μ =
      μ - (μ + BGG.Center.rho cartan standardBase) (matrixCoroot 1 2) • rootWeight 1 2 := by
  exact (BGG.Verma.rootDotWeight_eq cartan standardBase (matrixRoot 1 2 (by decide)) μ).trans
    (by rw [rootSystem_coroot_apply,coroot_matrixRoot,rootSystem_matrixRoot])

/-- The six explicit increments from the actual antidominant weight. -/
def orbitIncrement (a b : ℂ) (i : Fin 6) : cartan →ₗ[ℂ] ℂ :=
  ![simpleWeight 0 0,simpleWeight a 0,simpleWeight 0 b,simpleWeight (a+b) b,
    simpleWeight a (a+b),simpleWeight (a+b) (a+b)] i

/-- The genuine dot action has the displayed six root-coordinate values. -/
theorem orbitWeight_coordinates (lam : cartan →ₗ[ℂ] ℂ) (a b : ℂ)
    (ha : (lam+BGG.Center.rho cartan standardBase) (matrixCoroot 0 1) = -a)
    (hb : (lam+BGG.Center.rho cartan standardBase) (matrixCoroot 1 2) = -b) (i : Fin 6) :
    orbitWeight lam i = lam + orbitIncrement a b i := by
  have hs (x y : ℂ) : BGG.Center.dotAction cartan standardBase (simpleWeyl 0).val
      (lam+simpleWeight x y) = lam+simpleWeight (a-x+y) y := by
    rw [dot_simple_zero]
    have hp : (lam+simpleWeight x y+BGG.Center.rho cartan standardBase) (matrixCoroot 0 1) = -a+2*x-y := by
      change lam (matrixCoroot 0 1) + (simpleWeight x y) (matrixCoroot 0 1) + _ = _
      have h := ha
      change lam (matrixCoroot 0 1) + _ = _ at h
      simp [simpleWeight,rootWeight_matrixCoroot] at *
      linear_combination h
    rw [hp]
    ext h
    simp [simpleWeight]
    ring
  have ht (x y : ℂ) : BGG.Center.dotAction cartan standardBase (simpleWeyl 1).val
      (lam+simpleWeight x y) = lam+simpleWeight x (b+x-y) := by
    rw [dot_simple_one]
    have hp : (lam+simpleWeight x y+BGG.Center.rho cartan standardBase) (matrixCoroot 1 2) = -b-x+2*y := by
      change lam (matrixCoroot 1 2) + (simpleWeight x y) (matrixCoroot 1 2) + _ = _
      have h := hb
      change lam (matrixCoroot 1 2) + _ = _ at h
      simp [simpleWeight,rootWeight_matrixCoroot] at *
      linear_combination h
    rw [hp]
    ext h
    simp [simpleWeight]
    ring
  have hz : lam = lam+simpleWeight 0 0 := by simp [simpleWeight]
  have h0 : orbitWeight lam 0 = lam+simpleWeight 0 0 := by simp [orbitWeight,weylElement,BGG.Center.dotAction,simpleWeight]
  have h1 : orbitWeight lam 1 = lam+simpleWeight a 0 := by
    change BGG.Center.dotAction cartan standardBase (simpleWeyl 0).val lam = _
    conv_lhs => rw [hz]
    simpa using hs 0 0
  have h2 : orbitWeight lam 2 = lam+simpleWeight 0 b := by
    change BGG.Center.dotAction cartan standardBase (simpleWeyl 1).val lam = _
    conv_lhs => rw [hz]
    simpa using ht 0 0
  have h3 : orbitWeight lam 3 = lam+simpleWeight (a+b) b := by
    change BGG.Center.dotAction cartan standardBase ((simpleWeyl 0).val*(simpleWeyl 1).val) lam = _
    rw [BGG.Center.dotAction_mul]
    change BGG.Center.dotAction cartan standardBase (simpleWeyl 0).val (orbitWeight lam 2) = _
    rw [h2]
    simpa using hs 0 b
  have h4 : orbitWeight lam 4 = lam+simpleWeight a (a+b) := by
    change BGG.Center.dotAction cartan standardBase ((simpleWeyl 1).val*(simpleWeyl 0).val) lam = _
    rw [BGG.Center.dotAction_mul]
    change BGG.Center.dotAction cartan standardBase (simpleWeyl 1).val (orbitWeight lam 1) = _
    rw [h1]
    simpa [add_comm] using ht a 0
  have h5 : orbitWeight lam 5 = lam+simpleWeight (a+b) (a+b) := by
    change BGG.Center.dotAction cartan standardBase
      (((simpleWeyl 0).val*(simpleWeyl 1).val)*(simpleWeyl 0).val) lam = _
    rw [mul_assoc,BGG.Center.dotAction_mul]
    change BGG.Center.dotAction cartan standardBase (simpleWeyl 0).val (orbitWeight lam 4) = _
    rw [h4]
    simpa using hs a (a+b)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- The minimal regular antidominant hypotheses provide positive natural coordinate parameters. -/
theorem exists_orbit_parameters {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧
      (lam+BGG.Center.rho cartan standardBase) (matrixCoroot 0 1) = -(a:ℂ) ∧
      (lam+BGG.Center.rho cartan standardBase) (matrixCoroot 1 2) = -(b:ℂ) := by
  obtain ⟨a,ha,hea⟩ := hlam ⟨matrixRoot 0 1 (by decide),by simp [standardBase,simpleSupport]⟩
  obtain ⟨b,hb,heb⟩ := hlam ⟨matrixRoot 1 2 (by decide),by simp [standardBase,simpleSupport]⟩
  refine ⟨a,b,ha,hb,?_,?_⟩
  · simpa only [rootSystem_coroot_apply,coroot_matrixRoot] using hea
  · simpa only [rootSystem_coroot_apply,coroot_matrixRoot] using heb

/-- At the first simple-reflection weight, the actual longest and st Verma weight spaces have equal dimensions. -/
theorem verma_weight_top_eq_st {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) :
    BGG.weightCharacter (M:=BGG.Verma.Space cartan standardBase (orbitWeight lam 5)) (orbitWeight lam 1) =
      BGG.weightCharacter (M:=BGG.Verma.Space cartan standardBase (orbitWeight lam 3)) (orbitWeight lam 1) := by
  obtain ⟨a,b,ha,hb,hea,heb⟩ := exists_orbit_parameters hlam
  have hc := orbitWeight_coordinates lam (a:ℂ) (b:ℂ) hea heb
  have h51 : orbitWeight lam 1 = orbitWeight lam 5 + negativeSimpleWeight b (a+b) := by
    rw [hc 1,hc 5]
    ext h
    simp [orbitIncrement,simpleWeight,negativeSimpleWeight,Nat.cast_add]
    ring
  have h31 : orbitWeight lam 1 = orbitWeight lam 3 + negativeSimpleWeight b b := by
    rw [hc 1,hc 3]
    ext h
    simp [orbitIncrement,simpleWeight,negativeSimpleWeight,Nat.cast_add]
    ring
  rw [h51,verma_weightCharacter_A2,← h51,h31,verma_weightCharacter_A2]
  simp

/-- At the second simple-reflection weight, the actual longest and ts Verma weight spaces have equal dimensions. -/
theorem verma_weight_top_eq_ts {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) :
    BGG.weightCharacter (M:=BGG.Verma.Space cartan standardBase (orbitWeight lam 5)) (orbitWeight lam 2) =
      BGG.weightCharacter (M:=BGG.Verma.Space cartan standardBase (orbitWeight lam 4)) (orbitWeight lam 2) := by
  obtain ⟨a,b,ha,hb,hea,heb⟩ := exists_orbit_parameters hlam
  have hc := orbitWeight_coordinates lam (a:ℂ) (b:ℂ) hea heb
  have h52 : orbitWeight lam 2 = orbitWeight lam 5 + negativeSimpleWeight (a+b) a := by
    rw [hc 2,hc 5]
    ext h
    simp [orbitIncrement,simpleWeight,negativeSimpleWeight,Nat.cast_add]
    ring
  have h42 : orbitWeight lam 2 = orbitWeight lam 4 + negativeSimpleWeight a a := by
    rw [hc 2,hc 4]
    ext h
    simp [orbitIncrement,simpleWeight,negativeSimpleWeight,Nat.cast_add]
    ring
  rw [h52,verma_weightCharacter_A2,← h52,h42,verma_weightCharacter_A2]
  simp
end BGG.Examples.Sl3


