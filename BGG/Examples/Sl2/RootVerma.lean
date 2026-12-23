import BGG.Examples.Sl2.RootBase
import BGG.Verma.PBW

/-! Identification of the chosen positive subalgebra and both Verma constructions. -/
set_option Elab.async false
noncomputable section
namespace BGG.Sl2
open Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "H" => diagonalSubalgebra
set_option maxHeartbeats 350000
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
local notation "R" => rootSystem H
local notation "Δ" => standardBase
local notation "U" => Verma.U
local notation "w" => diagonalWeight

/-- The chosen raising generator is a nonzero multiple of the upper matrix unit. -/
theorem raising_scalar (i : standardBase.support) :
    ∃ c : ℂ, c ≠ 0 ∧ (generatorBasis H Δ).e i = c • e := by
  rw [simpleIndex_unique i]
  let b := generatorBasis H Δ
  let x := b.e simpleIndex
  have hn : e ≠ 0 := by
    intro hz
    have hv := congrArg (fun y : Algebra => y.val 0 1) hz
    norm_num [e,Matrix.single] at hv
  have hm : x ∈ (rootSpace H alpha.val).toSubmodule := by
    apply LieModule.weightSpace_le_genWeightSpace
    refine (LieModule.mem_weightSpace _ _).mpr fun t => ?_
    have he := ((generatorBasis H Δ).baseSupp_apply_smul_e simpleIndex t).symm
    rw [generatorBasis_baseSupp] at he
    exact he
  rw [toSubmodule_rootSpace_eq_span _ (diagonalSubalgebra.isNonZero_coe_root alpha)
    e hn e_mem_root] at hm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨c, ?_, hc.symm⟩
  intro hz
  exact (b.sl2 simpleIndex).e_ne_zero (hc.symm.trans (by rw [hz,zero_smul]))

theorem nPos_eq : nPos H Δ = positiveSubalgebra := by
  apply le_antisymm
  · apply LieSubalgebra.lieSpan_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨c,_,hc⟩ := raising_scalar i
    exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
  · obtain ⟨c,hc,he⟩ := raising_scalar simpleIndex
    have hm : (generatorBasis H Δ).e simpleIndex ∈ nPos H Δ :=
      LieSubalgebra.subset_lieSpan (Set.mem_range_self simpleIndex)
    rw [he] at hm
    have hu := (nPos H Δ).smul_mem c⁻¹ hm
    rw [inv_smul_smul₀ hc] at hu
    intro x hx
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact (nPos H Δ).smul_mem d hu

private def compareQuotient (μ : ℂ) (N : LieSubalgebra ℂ Algebra) (hn : N = positiveSubalgebra) :
    {φ : HighestWeightQuotient H N (w μ) ≃ₗ[U] Verma.Delta μ //
      φ (HighestWeightQuotient.generator H N (w μ)) = Verma.generator μ} := by
  subst N
  exact ⟨Verma.generalQuotientEquiv μ,Verma.fromGeneral_generator μ⟩

def vermaComparisonData (μ : ℂ) :
    {φ : BGG.Verma.Space H Δ (w μ) ≃ₗ[U] Verma.Delta μ //
      φ (BGG.Verma.generator H Δ (w μ)) = Verma.generator μ} :=
  compareQuotient μ (nPos H Δ) nPos_eq

def vermaComparison (μ : ℂ) :
    BGG.Verma.Space H Δ (w μ) ≃ₗ[U] Verma.Delta μ := (vermaComparisonData μ).val

@[simp] theorem vermaComparison_generator (μ : ℂ) :
    vermaComparison μ (BGG.Verma.generator H Δ (w μ)) = Verma.generator μ :=
  (vermaComparisonData μ).property

end BGG.Sl2
