import BGG.Examples.Sl4.Counterexample
import BGG.Weight.FacetSigns

/-! A test of the ordinary weight-order reading of Remark 7.3(2) in the
actual A₃ system. These two shifted weights belong to the same open chamber. -/
set_option Elab.async false
noncomputable section
namespace BGG.Examples.Sl4
open Module LieAlgebra LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical
local notation "Δ" => standardBase
local notation "Φ" => rootSystem cartan
local notation "ρ" => Center.rho cartan standardBase
local notation "Wt" => cartan →ₗ[ℂ] ℂ
local notation "α" => simpleRoot
local notation "dot" => Center.dotAction cartan standardBase
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false


def shiftedFirst : Wt := (5:ℂ) • α 0 + (2:ℂ) • α 1 + (2:ℂ) • α 2
def shiftedSecond : Wt := (3:ℂ) • α 0 - (2:ℂ) • α 1

def realWall (a : {i : cartan.root // standardBase.IsPos i}) : (cartan →ₗ[ℂ] ℂ) →ₗ[ℝ] ℝ where
  toFun v := (v ((Φ).coroot a.val)).re
  map_add' _ _ := by rw [LinearMap.add_apply,Complex.add_re]
  map_smul' r v := by
    change (r • v ((Φ).coroot a.val)).re = r • (v ((Φ).coroot a.val)).re
    rw [Complex.smul_re]

theorem first_value (i j : Fin 4) :
    shiftedFirst (matrixCoroot i j) = (![5,-3,0,-2] i - ![5,-3,0,-2] j : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [shiftedFirst,simpleRoot,rootWeight_matrixCoroot]

theorem second_value (i j : Fin 4) :
    shiftedSecond (matrixCoroot i j) = (![3,-5,2,0] i - ![3,-5,2,0] j : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [shiftedSecond,simpleRoot,rootWeight_matrixCoroot]

theorem sign_agreement (a : {i : cartan.root // standardBase.IsPos i}) :
    (0 < realWall a shiftedFirst ↔ 0 < realWall a shiftedSecond) ∧
    (realWall a shiftedFirst < 0 ↔ realWall a shiftedSecond < 0) ∧
    realWall a shiftedFirst ≠ 0 := by
  obtain ⟨a,ha⟩ := a
  obtain ⟨i,j,hij,rfl⟩ := root_exhaustive a
  change (0 < (shiftedFirst ((Φ).coroot (matrixRoot i j hij))).re ↔
      0 < (shiftedSecond ((Φ).coroot (matrixRoot i j hij))).re) ∧
    ((shiftedFirst ((Φ).coroot (matrixRoot i j hij))).re < 0 ↔
      (shiftedSecond ((Φ).coroot (matrixRoot i j hij))).re < 0) ∧
    (shiftedFirst ((Φ).coroot (matrixRoot i j hij))).re ≠ 0
  rw [rootSystem_coroot_apply,coroot_matrixRoot,first_value,second_value]
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num

theorem same_open_facet : shiftedSecond ∈ FacetSigns.facet realWall shiftedFirst ∧
    FacetSigns.regular realWall shiftedFirst :=
  ⟨⟨Set.ext (fun a => (sign_agreement a).1.symm),Set.ext (fun a => (sign_agreement a).2.1.symm)⟩,
    fun a => (sign_agreement a).2.2⟩

theorem both_integral :
    Center.IntegralWeight cartan Δ (shiftedFirst-ρ) ∧
      Center.IntegralWeight cartan Δ (shiftedSecond-ρ) := by
  have he (i : standardBase.support) : ∃ j : Fin 3, i.val = simpleIndex j := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (show i.val ∈ simpleSupport from i.property)
    exact ⟨j,hj.symm⟩
  constructor
  · intro i
    obtain ⟨j,hj⟩ := he i
    refine ⟨![7,-4,1] j,?_⟩
    rw [show (generatorBasis cartan Δ).h' i = (Φ).coroot i.val from
      Subtype.ext (generatorBasis_h cartan Δ i),hj,coroot_simpleIndex,LinearMap.sub_apply,rho_simpleCoroot]
    fin_cases j <;> norm_num [shiftedFirst,simpleRoot_simpleCoroot]
  · intro i
    obtain ⟨j,hj⟩ := he i
    refine ⟨![7,-8,1] j,?_⟩
    rw [show (generatorBasis cartan Δ).h' i = (Φ).coroot i.val from
      Subtype.ext (generatorBasis_h cartan Δ i),hj,coroot_simpleIndex,LinearMap.sub_apply,rho_simpleCoroot]
    fin_cases j <;> norm_num [shiftedSecond,simpleRoot_simpleCoroot]

end BGG.Examples.Sl4
