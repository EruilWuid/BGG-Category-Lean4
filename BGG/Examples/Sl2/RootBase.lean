import BGG.Examples.Sl2.Cartan
import BGG.Lie.RootTriangular
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-! The actual reduced root system of the diagonal Cartan in rank one. -/
noncomputable section
namespace BGG.Sl2
open Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "H" => diagonalSubalgebra
set_option maxHeartbeats 1500000
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
local notation "R" => rootSystem H

/-- The upper matrix unit is a root vector of weight two. -/
theorem e_mem_root : e ∈ rootSpace H (diagonalWeight 2) := by
  apply LieModule.weightSpace_le_genWeightSpace
  refine (LieModule.mem_weightSpace _ _).mpr fun x => ?_
  change ⁅x.val,e⁆ = (2 * x.val.val 0 0) • e
  conv_lhs => rw [diagonal_eq_smul x]
  rw [smul_lie,lie_h_e,smul_smul,mul_comm]

def alphaWeight : LieModule.Weight ℂ H Algebra where
  toFun := diagonalWeight 2
  genWeightSpace_ne_bot' := by
    intro hzero
    have hm := e_mem_root
    change e ∈ LieModule.genWeightSpace Algebra (diagonalWeight 2) at hm
    rw [hzero] at hm
    have hv := congrArg (fun x : Algebra => x.val 0 1) (show e = 0 from hm)
    norm_num [e,Matrix.single] at hv

def alpha : diagonalSubalgebra.root := by
  refine ⟨alphaWeight, ?_⟩
  have hn : alphaWeight.IsNonZero := by
    intro hz
    have he := congrFun hz hInDiagonal
    change diagonalWeight 2 hInDiagonal = 0 at he
    norm_num at he
  simpa [LieSubalgebra.root] using hn

theorem root_alpha : (R).root alpha = diagonalWeight 2 := by ext; rfl

theorem coroot_alpha : (R).coroot alpha = hInDiagonal := by
  let t := (R).coroot alpha
  have he : (R).root alpha t = 2 := (R).root_coroot_two alpha
  rw [root_alpha] at he
  change 2 * t.val.val 0 0 = 2 at he
  have hc : t.val.val 0 0 = 1 := by linear_combination (1/2 : ℂ) * he
  apply Subtype.ext
  exact (diagonal_eq_smul t).trans (by rw [hc,one_smul]; rfl)

/-- Reducedness leaves precisely one opposite pair. -/
theorem root_sign (a : diagonalSubalgebra.root) :
    (R).root a = (R).root alpha ∨ (R).root a = -(R).root alpha := by
  apply RootPairing.IsReduced.eq_or_eq_neg
  rw [LinearIndependent.pair_iff' ((R).ne_zero a)]
  intro hi
  have hn : (R).root a hInDiagonal ≠ 0 :=
    fun hz => (R).ne_zero a (weight_ext (by rw [hz,LinearMap.zero_apply]))
  apply hi (2 / (R).root a hInDiagonal)
  apply weight_ext
  rw [root_alpha,diagonalWeight_h,LinearMap.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hn]

/-- The singleton positive system, with both signed-span conditions. -/
def standardBase : (R).Base where
  support := {alpha}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    exact (R).ne_zero _
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    exact (R).ne_zero' _
  root_mem_or_neg_mem a := by
    rcases root_sign a with ha|ha
    · left
      exact AddSubmonoid.subset_closure ⟨alpha,by simp,ha.symm⟩
    · right
      exact AddSubmonoid.subset_closure ⟨alpha,by simp,by rw [ha,neg_neg]⟩
  coroot_mem_or_neg_mem a := by
    rcases root_sign a with ha|ha
    · left
      exact AddSubmonoid.subset_closure ⟨alpha,by simp,congrArg (R).coroot ((R).root.injective ha).symm⟩
    · right
      have hc := (R).coroot_eq_neg_iff.mpr ((R).root_eq_neg_iff.mp ha)
      exact AddSubmonoid.subset_closure ⟨alpha,by simp,by rw [hc,neg_neg]⟩

def simpleIndex : standardBase.support := ⟨alpha,Finset.mem_singleton_self _⟩

theorem simpleIndex_unique (i : standardBase.support) : i = simpleIndex :=
  Subtype.ext (Finset.mem_singleton.mp i.property)

end BGG.Sl2
