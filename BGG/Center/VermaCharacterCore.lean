import BGG.Center.HarishChandra
import BGG.Verma.PBW

/-! The Harish-Chandra character acts on the actual Verma module. -/
noncomputable section
namespace BGG.Center
open Module TensorProduct LieAlgebra.IsKilling
open BGG.Lie.RootTriangular BGG.PBW BGG.Enveloping
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

/-- Extract the coefficient of the highest-weight generator using actual PBW coordinates. -/
def highestCoefficient : Verma.Space H Δ μ →ₗ[K] K :=
  augmentation.toLinearMap.comp (Verma.pbwEquiv H Δ μ).toLinearMap

@[simp] theorem highestCoefficient_generator :
    highestCoefficient H Δ μ (Verma.generator H Δ μ) = 1 := by
  simp [highestCoefficient]

@[simp] theorem highestCoefficient_negative (x : UniversalEnvelopingAlgebra K (nNeg H Δ)) :
    highestCoefficient H Δ μ (envelopingMap (nNeg H Δ).incl x • Verma.generator H Δ μ) = augmentation x := by
  change augmentation (Verma.pbwEquiv H Δ μ _) = augmentation x
  rw [← Verma.pbwEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- The full upper Borel enveloping algebra acts by its induced character on the generator. -/
theorem borelEnveloping_smul_generator (y : UniversalEnvelopingAlgebra K (bPos H Δ)) :
    envelopingMap (bPos H Δ).incl y • Verma.generator H Δ μ =
      CharacterQuotient.character (Verma.borelCharacter H Δ μ) y • Verma.generator H Δ μ := by
  induction y using BGG.enveloping_induction with
  | hscalar r => simp [AlgHom.commutes]
  | hlie x =>
    rw [envelopingMap_iota, CharacterQuotient.character_iota]
    exact Verma.borel_generator_relation H Δ μ x
  | hmul a b ha hb =>
    rw [map_mul, mul_smul, hb, smul_comm, ha, ← mul_smul, map_mul, mul_comm]
  | hadd a b ha hb => simp only [map_add, add_smul, ha, hb]

/-- Evaluating the Cartan quotient agrees with the original Borel character. -/
theorem cartanEvaluation_borel (y : UniversalEnvelopingAlgebra K (bPos H Δ)) :
    cartanEvaluation H Δ μ (borelCartanEnveloping H Δ y) =
      CharacterQuotient.character (Verma.borelCharacter H Δ μ) y := by
  induction y using BGG.enveloping_induction with
  | hscalar r => simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  | hlie x =>
    change cartanEvaluation H Δ μ (envelopingMap (borelCartan H Δ) _) = _
    rw [envelopingMap_iota, cartanEvaluation_iota, CharacterQuotient.character_iota]
    rfl
  | hmul a b ha hb => simp only [map_mul, ha, hb]
  | hadd a b ha hb => simp only [map_add, ha, hb]

/-- The top coefficient of a cyclic vector is evaluation of its HC projection. -/
theorem highestCoefficient_smul_generator (a : UniversalEnvelopingAlgebra K L) :
    highestCoefficient H Δ μ (a • Verma.generator H Δ μ) =
      cartanEvaluation H Δ μ (harishChandraProjection H Δ a) := by
  obtain ⟨t,rfl⟩ := (negativeBorelPBWEquiv H Δ).surjective a
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [negativeBorelPBWEquiv_tmul, mul_smul, borelEnveloping_smul_generator,
      smul_comm, map_smul, highestCoefficient_negative, harishChandraProjection_factor,
      map_smul, cartanEvaluation_borel]
    exact mul_comm _ _
  | add s t hs ht => simp only [map_add, add_smul, hs, ht]


end BGG.Center



