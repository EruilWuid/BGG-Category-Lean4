import BGG.Center.VermaCharacterCore
import BGG.Verma.Weights

/-! The center acts on the entire actual Verma module by its HC character. -/
noncomputable section
namespace BGG.Center
open Module TensorProduct LieAlgebra.IsKilling
open BGG.Lie.RootTriangular BGG.PBW BGG.Enveloping
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
attribute [local instance] Verma.lieRingModule Verma.lieModule

/-- A central element preserves the highest-weight line. -/
theorem central_smul_generator_mem_highestWeight
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    z.val • Verma.generator H Δ μ ∈ LieModule.weightSpace (Verma.Space H Δ μ) μ := by
  rw [LieModule.mem_weightSpace]
  intro h
  change UniversalEnvelopingAlgebra.ι K (h : L) • (z.val • Verma.generator H Δ μ) = _
  rw [← mul_smul, Subalgebra.mem_center_iff.mp z.property, mul_smul,
    HighestWeightQuotient.cartan_generator, smul_comm]

/-- The center acts on the highest-weight generator by the HC character. -/
theorem central_smul_generator
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    z.val • Verma.generator H Δ μ = centralCharacter H Δ μ z • Verma.generator H Δ μ := by
  have hz := central_smul_generator_mem_highestWeight H Δ μ z
  change z.val • Verma.generator H Δ μ ∈
    (LieModule.weightSpace (Verma.Space H Δ μ) μ).toSubmodule at hz
  rw [Verma.highestWeightSpace_eq_span, Submodule.mem_span_singleton] at hz
  obtain ⟨c,hc⟩ := hz
  have he := congrArg (highestCoefficient H Δ μ) hc
  rw [map_smul, highestCoefficient_generator, smul_eq_mul, mul_one,
    highestCoefficient_smul_generator] at he
  exact hc.symm.trans (by rw [he]; rfl)

/-- Every vector in the Verma module has the same central character. -/
theorem central_smul
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) (v : Verma.Space H Δ μ) :
    z.val • v = centralCharacter H Δ μ z • v := by
  obtain ⟨x,rfl⟩ := (Verma.pbwEquiv H Δ μ).symm.surjective v
  rw [Verma.pbwEquiv_symm_apply, ← mul_smul,
    ← Subalgebra.mem_center_iff.mp z.property, mul_smul, central_smul_generator, smul_comm]

/-- The same central character descends to every quotient of this Verma module. -/
theorem central_smul_of_surjective {M : Type*} [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    (f : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] M) (hf : Function.Surjective f)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) (v : M) :
    z.val • v = centralCharacter H Δ μ z • v := by
  obtain ⟨w,rfl⟩ := hf v
  rw [← map_smul, central_smul H Δ μ]
  exact (f.restrictScalars K).map_smul _ _

end BGG.Center


