import BGG.Examples.Sl3.UniversalShapovalovExample
import Mathlib.Tactic.NoncommRing

/-! Ordered enveloping products for the selected simple triples of sl3 (§4.12(a,b)). -/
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

def raising (i : Fin 2) : U := ι ((G).e (simpleIndex i))
def lowering (i : Fin 2) : U := ι ((G).f (simpleIndex i))
def toral (i : Fin 2) : U := ι ((simpleCoroot i : cartan) : Algebra)

def lowerGamma : U := lowering 1 * lowering 0 - lowering 0 * lowering 1

theorem raising_lowering (i : Fin 2) :
    raising i * lowering i = lowering i * raising i + toral i := by
  have he := ((G).sl2 (simpleIndex i)).lie_e_f
  have hh : (G).h (simpleIndex i) = (simpleCoroot i : Algebra) :=
    congrArg Subtype.val (generator_simple_h i)
  apply sub_eq_iff_eq_add'.mp
  change ⁅ι ((G).e (simpleIndex i)),ι ((G).f (simpleIndex i))⁆ = _
  rw [← LieHom.map_lie,he,hh]
  rfl

theorem raising_other (i j : Fin 2) (h : i ≠ j) :
    raising i * lowering j = lowering j * raising i := by
  have hn : simpleIndex i ≠ simpleIndex j := by
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact simpleIndex_ne | exact simpleIndex_ne.symm
  apply sub_eq_zero.mp
  change ⁅ι ((G).e (simpleIndex i)),ι ((G).f (simpleIndex j))⁆ = 0
  rw [← LieHom.map_lie,(G).lie_e_f_ne _ _ hn,map_zero]

theorem toral_lowering (i j : Fin 2) (h : i ≠ j) :
    toral i * lowering j = lowering j * toral i + lowering j := by
  have he := (G).baseSupp_apply_smul_f (simpleIndex j) ((G).h' (simpleIndex i))
  rw [generator_simple_cartan _ _ h.symm,neg_smul,one_smul,neg_inj,generator_simple_h] at he
  apply sub_eq_iff_eq_add'.mp
  change ⁅ι (simpleCoroot i : Algebra),ι ((G).f (simpleIndex j))⁆ = _
  rw [← LieHom.map_lie,← show (G).f (simpleIndex j) =
    ⁅(simpleCoroot i : Algebra),(G).f (simpleIndex j)⁆ from he]
  rfl

theorem raising_toral (i j : Fin 2) :
    raising i * toral j = toral j * raising i -
      simpleRoot i (simpleCoroot j) • raising i := by
  have he := (G).baseSupp_apply_smul_e (simpleIndex i) ((G).h' (simpleIndex j))
  rw [generator_simple_root,generator_simple_h] at he
  apply eq_sub_iff_add_eq.mpr
  have h : toral j * raising i - raising i * toral j =
      simpleRoot i (simpleCoroot j) • raising i := by
    change ⁅ι (simpleCoroot j : Algebra),ι ((G).e (simpleIndex i))⁆ = _
    rw [← LieHom.map_lie,← show simpleRoot i (simpleCoroot j) • (G).e (simpleIndex i) =
      ⁅(simpleCoroot j : Algebra),(G).e (simpleIndex i)⁆ from he,map_smul]
    rfl
  rw [← h]
  abel

theorem raising_first_left :
    raising 0 * (lowering 0 * lowering 1) =
    lowering 0 * lowering 1 * raising 0 + lowering 1 * toral 0 + lowering 1 := by
  rw [← mul_assoc,raising_lowering,add_mul,mul_assoc,raising_other 0 1 (by decide),
    toral_lowering 0 1 (by decide)]
  noncomm_ring

theorem raising_first_right :
    raising 1 * (lowering 0 * lowering 1) =
      lowering 0 * lowering 1 * raising 1 + lowering 0 * toral 1 := by
  rw [← mul_assoc,raising_other 1 0 (by decide),mul_assoc,raising_lowering]
  noncomm_ring

theorem raising_gamma_left :
    raising 0 * lowerGamma = lowerGamma * raising 0 - lowering 1 := by
  rw [lowerGamma,mul_sub,raising_first_left,← mul_assoc,raising_other 0 1 (by decide),
    mul_assoc,raising_lowering]
  noncomm_ring

theorem raising_gamma_right :
    raising 1 * lowerGamma = lowerGamma * raising 1 + lowering 0 := by
  rw [lowerGamma,mul_sub,raising_first_right,← mul_assoc,raising_lowering,
    add_mul,mul_assoc,raising_other 1 0 (by decide),toral_lowering 1 0 (by decide)]
  noncomm_ring

theorem raising_gamma_toral_left :
    raising 0 * (lowerGamma * toral 1) = lowerGamma * toral 1 * raising 0 +
      lowerGamma * raising 0 - lowering 1 * toral 1 := by
  rw [← mul_assoc,raising_gamma_left,sub_mul,mul_assoc,raising_toral,simpleRoot_simpleCoroot]
  norm_num
  noncomm_ring

theorem raising_gamma_toral_right :
    raising 1 * (lowerGamma * toral 1) = lowerGamma * toral 1 * raising 1 -
      2 * (lowerGamma * raising 1) + lowering 0 * toral 1 := by
  rw [← mul_assoc,raising_gamma_right,add_mul,mul_assoc,raising_toral,simpleRoot_simpleCoroot]
  simp only [ite_true,two_smul]
  noncomm_ring

end BGG.Examples.Sl3
