import BGG.Verma.PBW
import BGG.Verma.Support

/-! Every nonzero homomorphism between Verma modules is injective. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

theorem pbwEquiv_negative_smul (μ : H →ₗ[K] K)
    (x : UniversalEnvelopingAlgebra K (nNeg H Δ)) (v : Space H Δ μ) :
    pbwEquiv H Δ μ (PBW.envelopingMap (nNeg H Δ).incl x • v) = x * pbwEquiv H Δ μ v := by
  apply (pbwEquiv H Δ μ).symm.injective
  simp only [LinearEquiv.symm_apply_apply, pbwEquiv_symm_apply, map_mul, mul_smul]
  rw [← pbwEquiv_symm_apply, LinearEquiv.symm_apply_apply]

variable {ν μ : H →ₗ[K] K}
  (f : Space H Δ ν →ₗ[UniversalEnvelopingAlgebra K L] Space H Δ μ)

theorem hom_generator_ne_zero (hf : f ≠ 0) : f (generator H Δ ν) ≠ 0 := by
  intro hz
  apply hf
  apply HighestWeightQuotient.hom_ext H (nPos H Δ) ν
  exact hz

/-- In negative PBW coordinates a Verma homomorphism is right multiplication. -/
theorem pbwEquiv_hom (v : Space H Δ ν) :
    pbwEquiv H Δ μ (f v) = pbwEquiv H Δ ν v * pbwEquiv H Δ μ (f (generator H Δ ν)) := by
  have hv : v = PBW.envelopingMap (nNeg H Δ).incl (pbwEquiv H Δ ν v) • generator H Δ ν := by
    rw [← pbwEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  conv_lhs => rw [hv]
  rw [map_smul, pbwEquiv_negative_smul]

/-- PBW and the domain property imply that a nonzero Verma homomorphism has zero kernel. -/
theorem hom_injective (hf : f ≠ 0) : Function.Injective f := by
  let := enveloping_isDomain (K := K) (L := nNeg H Δ)
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have hprod := pbwEquiv_hom H Δ f v
  rw [hv, map_zero] at hprod
  have hgen : pbwEquiv H Δ μ (f (generator H Δ ν)) ≠ 0 := by
    intro hz
    apply hom_generator_ne_zero H Δ f hf
    exact (pbwEquiv H Δ μ).injective (hz.trans (map_zero (pbwEquiv H Δ μ)).symm)
  have hz : pbwEquiv H Δ ν v = 0 := (mul_eq_zero.mp hprod.symm).resolve_right hgen
  exact (LinearEquiv.map_eq_zero_iff _).mp hz

attribute [local instance] lieRingModule lieModule

/-- A nonzero map between Verma modules can only lower the highest weight. -/
theorem highestWeight_le_of_hom_ne_zero (hf : f ≠ 0) :
    WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) ν μ := by
  apply weight_le_highest H Δ μ (v := f (generator H Δ ν)) ?_
    (hom_generator_ne_zero H Δ f hf)
  rw [LieModule.mem_weightSpace]
  intro h
  change UniversalEnvelopingAlgebra.ι K (h : L) • f (generator H Δ ν) = _
  rw [← map_smul, HighestWeightQuotient.cartan_generator]
  exact (f.restrictScalars K).map_smul _ _

/-- Distinct highest weights give nonisomorphic Verma modules. -/
theorem highestWeight_eq_of_equiv
    (e : Space H Δ ν ≃ₗ[UniversalEnvelopingAlgebra K L] Space H Δ μ) : ν = μ := by
  have hf : e.toLinearMap ≠ 0 := by
    intro hz
    have he := LinearMap.congr_fun hz (generator H Δ ν)
    exact generator_ne_zero H Δ ν (e.injective (he.trans (map_zero e).symm))
  have hg : e.symm.toLinearMap ≠ 0 := by
    intro hz
    have he := LinearMap.congr_fun hz (generator H Δ μ)
    exact generator_ne_zero H Δ μ (e.symm.injective (he.trans (map_zero e.symm).symm))
  exact weightLE_antisymm Δ.linearIndepOn_root
    (highestWeight_le_of_hom_ne_zero H Δ e.toLinearMap hf)
    (highestWeight_le_of_hom_ne_zero H Δ e.symm.toLinearMap hg)

end BGG.Verma



