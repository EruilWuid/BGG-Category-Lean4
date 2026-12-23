import BGG.Jantzen.LocalDeformation
import BGG.Jantzen.PolynomialDeformation

/-! Actual reduction of the local DVR deformation to the original Verma module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable (K : Type*) [Field K]

/-- Denominators outside (T) have nonzero evaluation at zero. -/
theorem localEval_denominator (p : (parameterIdeal K).primeCompl) :
    IsUnit (Polynomial.aeval (0 : K) (p : Polynomial K)) := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  apply p.property
  change (p : Polynomial K) ∈ Ideal.span {Polynomial.X}
  rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
  simpa only [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Algebra.algebraMap_self_apply] using hz

/-- The actual coefficient specialization K[T]_(T) to K. -/
def localEval : LocalRing K →ₐ[K] K := IsLocalization.liftAlgHom (localEval_denominator K)

@[simp] theorem localEval_polynomial (p : Polynomial K) :
    localEval K (algebraMap (Polynomial K) (LocalRing K) p) = Polynomial.aeval (0 : K) p :=
  IsLocalization.lift_eq (localEval_denominator K) p

@[simp] theorem localEval_parameter : localEval K (localParameter K) = 0 := by
  rw [localParameter, localEval_polynomial, Polynomial.aeval_X]

theorem localEval_surjective : Function.Surjective (localEval K) := by
  intro a
  exact ⟨algebraMap K (LocalRing K) a, by simp⟩

/-- A local fraction evaluates to zero exactly when its numerator is divisible by T. -/
theorem local_parameter_exact :
    Function.Exact (fun a : LocalRing K => localParameter K * a) (localEval K) := by
  intro z
  constructor
  · intro hz
    obtain ⟨p,q,rfl⟩ := IsLocalization.exists_mk'_eq (parameterIdeal K).primeCompl z
    have hp : Polynomial.aeval (0 : K) p = 0 := by
      have he := (IsLocalization.lift_mk'_spec (localEval_denominator K) p 0 q).mp hz
      simpa using he
    have hd : Polynomial.X ∣ p := by
      rw [Polynomial.X_dvd_iff]
      simpa only [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Algebra.algebraMap_self_apply] using hp
    obtain ⟨r,hr⟩ := hd
    refine ⟨IsLocalization.mk' (LocalRing K) r q, ?_⟩
    change algebraMap (Polynomial K) (LocalRing K) Polynomial.X * _ = _
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, ← hr]
  · rintro ⟨a,rfl⟩
    rw [map_mul, localEval_parameter, zero_mul]

variable {K} {L : Type*} [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

/-- Local evaluation specializes the deformed character to the original character. -/
theorem localEval_character :
    (localEval K).comp (character H Δ μ (localParameter K)) =
      CharacterQuotient.character (Verma.borelCharacter H Δ μ) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext x
  simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
    character, CharacterQuotient.character, UniversalEnvelopingAlgebra.lift_ι_apply]
  change localEval K (weight H Δ μ (localParameter K)
    (BGG.Lie.Triangular.cartanProjection (generatorBasis H Δ) x)) = _
  simp only [weight_apply, map_add, map_mul, localEval_parameter, zero_mul, add_zero, AlgHom.commutes]
  rfl

/-- Evaluation of the actual local induced module into the original Verma module. -/
def localEvaluate : LocalSpace H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Verma.Space H Δ μ :=
  (Verma.inducedBorelEquiv H Δ μ).toLinearMap.comp
    (CoefficientInduction.specialize (PBW.envelopingMap (bPos H Δ).incl)
      (character H Δ μ (localParameter K))
      (CharacterQuotient.character (Verma.borelCharacter H Δ μ))
      (localEval K) (localEval_character H Δ μ))

theorem localEvaluate_surjective : Function.Surjective (localEvaluate H Δ μ) :=
  (Verma.inducedBorelEquiv H Δ μ).surjective.comp
    (CoefficientInduction.specialize_surjective _ _ _ _ _ (localEval_surjective K))

/-- Its exact kernel is multiplication by the actual local parameter. -/
theorem localEvaluate_eq_zero_iff (x : LocalSpace H Δ μ) :
    localEvaluate H Δ μ x = 0 ↔ ∃ y, localParameter K • y = x := by
  change (Verma.inducedBorelEquiv H Δ μ) (CoefficientInduction.specialize _ _ _ _ _ x) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  exact CoefficientInduction.specialize_eq_zero_iff
    (PBW.envelopingMap (nNeg H Δ).incl) (PBW.envelopingMap (bPos H Δ).incl)
    (Enveloping.negativeBorelPBWEquiv H Δ) (Enveloping.negativeBorelPBWEquiv_tmul H Δ)
    _ _ _ _ (localParameter K) (local_parameter_exact K) x

/-- The actual local-parameter multiple submodule, preserved by U(g). -/
def localMultiples : Submodule (UniversalEnvelopingAlgebra K L) (LocalSpace H Δ μ) :=
  LinearMap.range (CoefficientInduction.coefficientMap (PBW.envelopingMap (bPos H Δ).incl)
    (character H Δ μ (localParameter K)) (localParameter K))

theorem mem_localMultiples (x : LocalSpace H Δ μ) :
    x ∈ localMultiples H Δ μ ↔ ∃ y, localParameter K • y = x := by
  change (∃ y, CoefficientInduction.coefficientMap _ _ (localParameter K) y = x) ↔ _
  simp only [← CoefficientInduction.coefficient_smul (PBW.envelopingMap (nNeg H Δ).incl)
    (PBW.envelopingMap (bPos H Δ).incl) (Enveloping.negativeBorelPBWEquiv H Δ)
    (Enveloping.negativeBorelPBWEquiv_tmul H Δ)]

theorem ker_localEvaluate : LinearMap.ker (localEvaluate H Δ μ) = localMultiples H Δ μ := by
  ext x
  exact (localEvaluate_eq_zero_iff H Δ μ x).trans (mem_localMultiples H Δ μ x).symm

/-- Actual local parameter reduction is the original Verma module. -/
def localReductionEquiv :
    (LocalSpace H Δ μ ⧸ localMultiples H Δ μ) ≃ₗ[UniversalEnvelopingAlgebra K L]
      Verma.Space H Δ μ :=
  (Submodule.quotEquivOfEq _ _ (ker_localEvaluate H Δ μ).symm).trans
    ((localEvaluate H Δ μ).quotKerEquivOfSurjective (localEvaluate_surjective H Δ μ))

end BGG.Jantzen.Deformation


