import BGG.Examples.Sl3.RankTwoSingularVector
import BGG.Examples.Sl3.RankTwoProducts
import BGG.Center.DominantShift
import BGG.Verma.IntegralRootEmbedding

/-! The nonsimple affine hyperplane and coefficient dependence of §4.12(c,d). -/
set_option Elab.async false
noncomputable section
namespace BGG.Examples.Sl3
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.lieRingModule Verma.lieModule
local notation "Δ" => standardBase
local notation "U" => UniversalEnvelopingAlgebra ℂ Algebra
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "G" => generatorBasis cartan Δ
local notation "a₀" => simpleIndex 0
local notation "a₁" => simpleIndex 1
local notation "Wt" => cartan →ₗ[ℂ] ℂ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable (lam : Wt)
local notation "V" => Verma.Space cartan Δ lam
local notation "v₀" => Verma.generator cartan Δ lam
local notation "v₁" => Verma.rankTwoFirst cartan Δ lam (a₀) (a₁)
local notation "v₂" => Verma.rankTwoSecond cartan Δ lam (a₀) (a₁)
local notation "a" => lam (simpleCoroot 0)
local notation "b" => lam (simpleCoroot 1)
local notation "γ" => rootWeight 0 2
local notation "HW" => HighestWeightQuotient.IsHighestWeight cartan (nPos cartan Δ)
local notation "γᵢ" => matrixRoot 0 2 (by decide)
local notation "ρ" => Center.rho cartan Δ
local notation "sγ" => RootPairing.Equiv.reflection (rootSystem cartan) (γᵢ)
local notation "ω₁" => Center.fundamentalWeight cartan Δ (a₀)
local notation "ω₂" => Center.fundamentalWeight cartan Δ (a₁)

theorem gamma_coroot : (rootSystem cartan).coroot (γᵢ) = simpleCoroot 0 + simpleCoroot 1 := by
  rw [rootSystem_coroot_apply,coroot_matrixRoot,simpleCoroot_eq,simpleCoroot_eq]
  norm_num
  exact (matrixCoroot_add 0 1 2).symm

theorem gamma_wall_iff :
    (lam+ρ) ((rootSystem cartan).coroot (γᵢ)) = 1 ↔ a+b = -1 := by
  have hr (i : Fin 2) : ρ (simpleCoroot i) = 1 := by
    rw [← generator_simple_h,Center.rho_coroot]
  rw [gamma_coroot,LinearMap.add_apply,map_add,map_add,hr,hr]
  constructor <;> intro he <;> linear_combination he

theorem gamma_dot (hw : a+b = -1) :
    Center.dotAction cartan Δ (sγ) lam = lam - γ := by
  rw [Verma.rootDotWeight_eq,(gamma_wall_iff lam).mpr hw,one_smul,rootSystem_matrixRoot]

theorem gamma_wall_vector (hw : a+b = -1) :
    twoVector lam 1 (-b) ≠ 0 ∧ HW (lam-γ) (twoVector lam 1 (-b)) := by
  rw [twoVector_nonzero_highest_iff]
  exact ⟨hw,one_ne_zero,(mul_one _).symm⟩

theorem gamma_wall_unique (r s : ℂ) (hz : twoVector lam r s ≠ 0)
    (he : HW (lam-γ) (twoVector lam r s)) :
    r ≠ 0 ∧ twoVector lam r s = r • twoVector lam 1 (-b) := by
  obtain ⟨_,hr,hs⟩ := (twoVector_nonzero_highest_iff lam r s).mp ⟨hz,he⟩
  refine ⟨hr,?_⟩
  rw [hs,twoVector,twoVector]
  module

theorem wall_minus_first :
    twoVector (-(ω₁)) 1 0 ≠ 0 ∧
      HW (-(ω₁)-γ) (twoVector (-(ω₁)) 1 0) := by
  rw [twoVector_nonzero_highest_iff,LinearMap.neg_apply,LinearMap.neg_apply,
    ← generator_simple_h,← generator_simple_h]
  simp [simpleIndex_ne]

theorem wall_minus_second :
    twoVector (-(ω₂)) 1 1 ≠ 0 ∧
      HW (-(ω₂)-γ) (twoVector (-(ω₂)) 1 1) := by
  rw [twoVector_nonzero_highest_iff,LinearMap.neg_apply,LinearMap.neg_apply,
    ← generator_simple_h,← generator_simple_h]
  simp [simpleIndex_ne.symm]

/-- A single pair of scalar coefficients cannot serve at both weights. -/
theorem no_fixed_coefficients (r s : ℂ)
    (h₁ : HW (-(ω₁)-γ) (twoVector (-(ω₁)) r s))
    (h₂ : HW (-(ω₂)-γ) (twoVector (-(ω₂)) r s)) : r = 0 ∧ s = 0 := by
  have h₁' := ((twoVector_highest_iff _ _ _).mp h₁).2
  have h₂' := ((twoVector_highest_iff _ _ _).mp h₂).2
  rw [LinearMap.neg_apply,← generator_simple_h,Center.fundamentalWeight_coroot] at h₁' h₂'
  simp only [ite_eq_right simpleIndex_ne,ite_true,neg_zero,zero_mul,zero_add] at h₁' h₂'
  exact ⟨by linear_combination h₁' - h₂',h₁'⟩

end BGG.Examples.Sl3
