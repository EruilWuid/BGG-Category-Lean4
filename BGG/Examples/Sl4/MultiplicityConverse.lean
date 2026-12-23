import BGG.CategoryO.DominantMultiplicityLift
import BGG.Examples.Sl4.SingularRadical
import BGG.Verma.DominantMaximal

/-! Humphreys §5.1. The maximal submodule of the principal Verma
in type A₃ is a sum of embedded Verma modules, but the Verma has a
repeated composition factor. -/
set_option Elab.async false
noncomputable section
namespace BGG.Examples.Sl4.Singular
open Module LieAlgebra LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Verma
open scoped Classical
local notation "Δ" => standardBase
local notation "Φ" => rootSystem cartan
local notation "ρ" => Center.rho cartan standardBase
local notation "Wt" => cartan →ₗ[ℂ] ℂ
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem shifted_integral : DominantIntegral cartan Δ (lam + ρ) := by
  intro i
  obtain ⟨j,rfl⟩ := label_exhaustive i
  refine ⟨![0,1,0] j,?_⟩
  rw [LinearMap.add_apply,Center.rho_coroot,lam_coordinates]
  fin_cases j <;> norm_num

theorem principal_repeat :
    ∃ ν : Wt, 1 < characterMultiplicity cartan Δ (isInCategoryO cartan Δ 0) ν := by
  obtain ⟨μ,hμ⟩ := repeated_factor
  obtain ⟨ν,hν⟩ := TranslationExercises.lift_to_principal cartan Δ lam μ integral shifted_integral
    (lt_trans (by decide : (0:ℤ)<1) hμ)
  exact ⟨ν,by rw [hν];exact hμ⟩

theorem principal_generated :
    properVermaSum cartan Δ 0 = maximalSubmodule cartan Δ 0 := by
  have hd : DominantIntegral cartan Δ 0 := fun _ => ⟨0,by simp⟩
  refine le_antisymm (properVermaSum_le_maximal cartan Δ 0) ?_
  rw [DominantMaximal.maximalSubmodule_eq_reflectionSum cartan Δ 0 hd,
    DominantMaximal.reflectionSum]
  apply iSup_le
  intro i
  let m := (hd i).choose
  let f := Center.reflectionVermaHom cartan Δ 0 i m (hd i).choose_spec
  let ν : Wt := 0 - ((m+1 : ℕ) : ℂ) • (generatorBasis cartan Δ).baseSupp i
  have hν : ν ≠ 0 := by
    unfold ν
    rw [generatorBasis_baseSupp]
    exact fun he => (smul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
      ((Φ).ne_zero i.val)) (sub_eq_self.mp he)
  exact le_iSup_of_le ν (le_iSup_of_le hν (le_iSup_of_le f
    (le_iSup_of_le (reflectionVermaHom_injective cartan Δ 0 i m (hd i).choose_spec) le_rfl)))

theorem converse_fails :
    properVermaSum cartan Δ 0 = maximalSubmodule cartan Δ 0 ∧
    ∃ ν : Wt, 1 < characterMultiplicity cartan Δ (isInCategoryO cartan Δ 0) ν :=
  ⟨principal_generated,principal_repeat⟩

end BGG.Examples.Sl4.Singular
