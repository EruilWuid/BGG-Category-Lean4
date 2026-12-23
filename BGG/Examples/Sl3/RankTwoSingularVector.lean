import BGG.Examples.Sl3.ShapovalovExample
import BGG.Examples.Sl3.PrincipalCharacters
import BGG.CategoryO.HighestWeight

/-! The two scalar equations and all their solutions in the actual sl3 Verma module (§4.12(d)). -/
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

def twoVector (r s : ℂ) : V := r • (v₁) + s • (v₂)

theorem twoVector_eq_zero_iff (r s : ℂ) : twoVector lam r s = 0 ↔ r = 0 ∧ s = 0 := by
  constructor
  · intro hz
    have hi := Verma.rankTwoFamily_independent cartan Δ lam (a₀) (a₁)
      simpleIndex_ne (generator_simple_cartan 1 0 (by decide)) (generator_simple_cartan 0 1 (by decide))
    have he : ∑ i : Fin 2, (![r,s] i) • (Verma.rankTwoFamily cartan Δ lam (a₀) (a₁) i) = 0 := by
      rw [Fin.sum_univ_two]
      exact hz
    have h := Fintype.linearIndependent_iff.mp hi _ he
    exact ⟨h 0,h 1⟩
  · rintro ⟨rfl,rfl⟩
    simp [twoVector]

theorem twoVector_weight (r s : ℂ) (h : cartan) :
    ι (h : Algebra) • twoVector lam r s = (lam - γ) h • twoVector lam r s := by
  change ⁅h,twoVector lam r s⁆ = _
  rw [twoVector,lie_add,lie_smul,lie_smul,Verma.rankTwoFirst_weight,Verma.rankTwoSecond_weight,
    generator_simple_root,generator_simple_root,highestRoot_eq,sub_add_eq_sub_sub]
  module

theorem twoVector_raise_zero (r s : ℂ) :
    ⁅(G).e (a₀),twoVector lam r s⁆ =
      (r * (a + 1) - s) • Center.lowerVector cartan Δ lam (a₁) 1 := by
  have hc := generator_simple_cartan 1 0 (by decide)
  rw [twoVector,lie_add,lie_smul,lie_smul,
    Verma.raising_rankTwoFirst_left _ _ _ _ _ simpleIndex_ne hc,
    Verma.raising_rankTwoSecond_left _ _ _ _ _ simpleIndex_ne hc,generator_simple_h]
  module

theorem twoVector_raise_one (r s : ℂ) :
    ⁅(G).e (a₁),twoVector lam r s⁆ =
      (b*r+s) • Center.lowerVector cartan Δ lam (a₀) 1 := by
  have hc := generator_simple_cartan 0 1 (by decide)
  rw [twoVector,lie_add,lie_smul,lie_smul,
    Verma.raising_rankTwoFirst_right _ _ _ _ _ simpleIndex_ne,
    Verma.raising_rankTwoSecond_right _ _ _ _ _ simpleIndex_ne hc,generator_simple_h]
  module

theorem twoVector_highest_iff (r s : ℂ) :
    HW (lam-γ) (twoVector lam r s) ↔ r*(a+1)-s = 0 ∧ b*r+s = 0 := by
  constructor
  · intro hv
    have hz (i : standardBase.support) : ⁅(G).e i,twoVector lam r s⁆ = 0 :=
      hv.1 ⟨_,LieSubalgebra.subset_lieSpan (Set.mem_range_self i)⟩
    have h₀ := hz (a₀)
    have h₁ := hz (a₁)
    rw [twoVector_raise_zero] at h₀
    rw [twoVector_raise_one] at h₁
    exact ⟨(smul_eq_zero.mp h₀).resolve_right (Center.lowerVector_ne_zero _ _ _ _ _),
      (smul_eq_zero.mp h₁).resolve_right (Center.lowerVector_ne_zero _ _ _ _ _)⟩
  · rintro ⟨h₀,h₁⟩
    refine ⟨?_,twoVector_weight lam r s⟩
    intro x
    refine lie_eq_zero_of_mem_lieSpan_generators (G).e (twoVector lam r s) ?_ x.property
    intro i
    obtain ⟨k,rfl⟩ := simpleIndexEquiv.surjective i
    change ⁅(G).e (simpleIndex k),twoVector lam r s⁆ = 0
    fin_cases k
    · exact (twoVector_raise_zero lam r s).trans (by rw [h₀,zero_smul])
    · exact (twoVector_raise_one lam r s).trans (by rw [h₁,zero_smul])

theorem twoVector_nonzero_highest_iff (r s : ℂ) :
    (twoVector lam r s ≠ 0 ∧ HW (lam-γ) (twoVector lam r s)) ↔
      a + b = -1 ∧ r ≠ 0 ∧ s = -b * r := by
  rw [twoVector_highest_iff,ne_eq,twoVector_eq_zero_iff]
  constructor
  · rintro ⟨hn,h₀,h₁⟩
    have hr : r ≠ 0 := fun h => hn ⟨h,by simpa only [h,mul_zero,zero_add] using h₁⟩
    have he : (a + b + 1)*r = 0 := by linear_combination h₀+h₁
    exact ⟨eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp he).resolve_right hr),hr,
      by linear_combination h₁⟩
  · rintro ⟨hw,hr,rfl⟩
    refine ⟨fun h => hr h.1,?_,by ring⟩
    linear_combination r * hw

end BGG.Examples.Sl3
