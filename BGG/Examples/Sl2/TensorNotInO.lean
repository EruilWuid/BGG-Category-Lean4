import BGG.Examples.Sl2.VermaTensorFiltration
import BGG.Enveloping.Noetherian
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! A tensor product of two rank-one Verma modules fails finite generation (§1.5). -/
noncomputable section
namespace BGG.Sl2.Verma.TensorFiltration
open Module
open scoped TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction

variable (μ ν : ℂ)
local notation "T" => Delta μ ⊗[ℂ] Delta ν
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
attribute [local instance] diagonalAction diagonalTower diagonalComm

/-- Monomial pairs give an actual basis of the tensor product. -/
def pairBasis : Basis (ℕ × ℕ) ℂ T :=
  (quotientBasis μ).tensorProduct (quotientBasis ν)

theorem pairBasis_apply (i j : ℕ) : pairBasis μ ν (i,j) = pair μ ν i j := by
  rw [pairBasis,Basis.tensorProduct_apply,quotientBasis_apply,quotientBasis_apply]
  rfl

/-- The alternating coefficient along total degree d. -/
def detector (d : ℕ) : T →ₗ[ℂ] ℂ :=
  (pairBasis μ ν).constr ℂ (fun p => if p.1+p.2 = d then (-1 : ℂ)^p.2 else 0)

theorem detector_apply (d i j : ℕ) :
    detector μ ν d (pair μ ν i j) = if i+j = d then (-1 : ℂ)^j else 0 := by
  rw [← pairBasis_apply,detector,Basis.constr_basis]

/-- The two adjacent contributions of a diagonal lowering cancel. -/
theorem detector_lower (d : ℕ) (z : T) : detector μ ν d (ι f • z) = 0 := by
  let p := (detector μ ν d).comp (BGG.restrictEnveloping (k := ℂ) (g := Algebra) (M := T) f)
  have hp : p = 0 := by
    apply (pairBasis μ ν).ext
    rintro ⟨i,j⟩
    rw [pairBasis_apply]
    change detector μ ν d (ι f • pair μ ν i j) = 0
    rw [lower_pair,map_add,detector_apply,detector_apply,show i+1+j = i+(j+1) by omega]
    split <;> simp [pow_succ]
  exact LinearMap.congr_fun hp z

/-- The degree n+1 functional vanishes on level n of the filtration. -/
theorem detector_stage (n : ℕ) : level μ ν n ≤ (detector μ ν (n+1)).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,r,rfl⟩
  change detector μ ν (n+1) ((ι f)^r • pair μ ν i 0) = 0
  cases r with
  | zero =>
    rw [pow_zero,one_smul,detector_apply,ite_eq_right (by omega)]
  | succ r => rw [pow_succ',mul_smul,detector_lower]

/-- The horizontal vector of degree n+1 detects strict growth. -/
theorem stage_lt_succ (n : ℕ) : stage μ ν n < stage μ ν (n+1) := by
  refine lt_of_le_not_ge (stage_monotone μ ν (Nat.le_succ n)) ?_
  intro h
  have hx : pair μ ν (n+1) 0 ∈ stage μ ν (n+1) := axis_mem μ ν le_rfl
  have hz : detector μ ν (n+1) (pair μ ν (n+1) 0) = 0 := detector_stage μ ν n (h hx)
  simp [detector_apply] at hz

/-- The diagonal tensor of two Verma modules is not finitely generated over U. -/
theorem tensor_not_finite : ¬ Module.Finite U T := by
  intro hfin
  let : IsNoetherianRing U := BGG.enveloping_isNoetherianRing
  let s : ℕ →o Submodule U T := ⟨stage μ ν,stage_monotone μ ν⟩
  have hN : IsNoetherian U T := inferInstance
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN s
  exact (stage_lt_succ μ ν n).ne (hn (n+1) (Nat.le_succ n))

/-- The tensor product fails the first axiom of category O for all complex parameters. -/
theorem tensor_not_in_categoryO :
    ¬ IsInCategoryO ℂ Algebra diagonalSubalgebra positiveSubalgebra T :=
  fun h => tensor_not_finite μ ν h.1

end BGG.Sl2.Verma.TensorFiltration
