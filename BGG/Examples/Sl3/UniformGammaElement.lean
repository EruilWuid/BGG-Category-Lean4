import BGG.Examples.Sl3.RankTwoWall
import BGG.Examples.Sl3.NegativeGammaBasis
import BGG.Verma.ShapovalovElement

/-! A single element of the actual lower Borel for the entire nonsimple wall of §4.12(e). -/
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

open BGG.PBW
local notation "UB" => UniversalEnvelopingAlgebra ℂ (bNeg cartan Δ)
local notation "j₋" => PBW.envelopingMap (LieSubalgebra.incl (nNeg cartan Δ))
local notation "jᵇ" => PBW.envelopingMap (LieSubalgebra.incl (bNeg cartan Δ))
local notation "n" => PBW.envelopingMap (Verma.negativeToLowerBorel cartan Δ)
local notation "t" => PBW.envelopingMap (Verma.cartanToLowerBorel cartan Δ)

def uniformGamma : UB :=
  n (rankTwoNegative 0) - n (rankTwoNegative 1) * t (ι (simpleCoroot 1))

theorem uniformGamma_image :
    jᵇ uniformGamma = lowering 0 * lowering 1 - lowerGamma * toral 1 := by
  rw [uniformGamma,map_sub,map_mul,Verma.enveloping_negativeToLowerBorel,
    Verma.enveloping_negativeToLowerBorel,Verma.enveloping_cartanToLowerBorel,
    negativeFirst_image,negativeSecond_image,envelopingMap_iota]
  rfl

theorem uniformGamma_weight (h : cartan) :
    ⁅ι (h : Algebra),jᵇ uniformGamma⁆ = (-γ) h • jᵇ uniformGamma := by
  have hv (k : Fin 2) : ⁅ι (h : Algebra),j₋ (rankTwoNegative k)⁆ =
      (-γ) h • j₋ (rankTwoNegative k) := by
    have hm := (negativeGammaBasis k).property
    rw [negativeGammaBasis_apply,negative_gamma] at hm
    exact (Verma.negativePiece_iff cartan Δ _ _).mp hm h
  have hcomm (x y z : U) : ⁅x,y*z⁆ = ⁅x,y⁆*z+y*⁅x,z⁆ := by
    simp only [Ring.lie_def,sub_mul,mul_sub,mul_assoc]
    abel
  rw [uniformGamma,map_sub,map_mul,Verma.enveloping_negativeToLowerBorel,
    Verma.enveloping_negativeToLowerBorel,Verma.enveloping_cartanToLowerBorel,
    lie_sub,hcomm,hv,hv,Verma.cartanEnveloping_commutator cartan Δ,
    mul_zero,add_zero,smul_mul_assoc,smul_sub]

theorem uniformGamma_apply :
    jᵇ uniformGamma • (v₀) = twoVector lam 1 (-b) := by
  rw [uniformGamma,map_sub,map_mul,Verma.enveloping_negativeToLowerBorel,
    Verma.enveloping_negativeToLowerBorel,Verma.enveloping_cartanToLowerBorel,
    envelopingMap_iota,sub_smul,mul_smul]
  have he : ι (simpleCoroot 1 : Algebra) • (v₀) = b • (v₀) :=
    HighestWeightQuotient.cartan_generator cartan (nPos cartan Δ) lam (simpleCoroot 1)
  rw [show ι (cartan.incl (simpleCoroot 1)) • (v₀) = _ from he,smul_comm (j₋ _) (b),
    rankTwoNegative_smul,rankTwoNegative_smul,twoVector,one_smul,neg_smul,sub_eq_add_neg]
  rfl

theorem uniformGamma_highest (hw : a + b = -1) :
    jᵇ uniformGamma • (v₀) ≠ 0 ∧
      HW (Center.dotAction cartan Δ (sγ) lam) (jᵇ uniformGamma • (v₀)) := by
  rw [uniformGamma_apply,gamma_dot lam hw]
  exact gamma_wall_vector lam hw

/-- The resulting injection has the prescribed singular vector, without
a choice of scalar at each specialization. -/
theorem uniformGamma_embedding (hw : a + b = -1) :
    ∃ f : Verma.Space cartan Δ (Center.dotAction cartan Δ (sγ) lam) →ₗ[U] V,
      Function.Injective f ∧ f (Verma.generator cartan Δ (Center.dotAction cartan Δ (sγ) lam)) =
        jᵇ uniformGamma • (v₀) := by
  obtain ⟨hn,he⟩ := uniformGamma_highest lam hw
  let f := HighestWeightQuotient.lift cartan (nPos cartan Δ) _ he
  have hf := HighestWeightQuotient.lift_generator cartan (nPos cartan Δ) _ he
  exact ⟨f,Verma.hom_injective cartan Δ f (fun hz =>
    hn (hf.symm.trans (LinearMap.congr_fun hz _))),hf⟩

end BGG.Examples.Sl3
