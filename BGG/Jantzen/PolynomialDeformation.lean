import BGG.Jantzen.Deformation
import BGG.Jantzen.CoefficientSpecialization
import BGG.Verma.InductionCharacter
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Polynomial deformation specializes, with kernel exactly T times the actual module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing
namespace BGG.Jantzen.Deformation
open scoped TensorProduct
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

/-- The genuine polynomial one-parameter induced module. -/
abbrev PolynomialSpace := Space H Δ μ (Polynomial.X : Polynomial K)

/-- Evaluation at zero carries the deformed enveloping character to the original one. -/
theorem eval_character :
    (Polynomial.aeval (0 : K)).comp (character H Δ μ (Polynomial.X : Polynomial K)) =
      CharacterQuotient.character (Verma.borelCharacter H Δ μ) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext x
  simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
    character, CharacterQuotient.character, UniversalEnvelopingAlgebra.lift_ι_apply]
  change Polynomial.aeval (0 : K) (weight H Δ μ (Polynomial.X : Polynomial K)
    (BGG.Lie.Triangular.cartanProjection (generatorBasis H Δ) x)) = _
  simp only [weight_apply, map_add, map_mul, Polynomial.aeval_X, zero_mul, add_zero,
    AlgHom.commutes]
  rfl

/-- The evaluation map into the actual original Verma quotient. -/
def evaluate : PolynomialSpace H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Verma.Space H Δ μ :=
  (Verma.inducedBorelEquiv H Δ μ).toLinearMap.comp
    (CoefficientInduction.specialize (PBW.envelopingMap (bPos H Δ).incl)
      (character H Δ μ (Polynomial.X : Polynomial K))
      (CharacterQuotient.character (Verma.borelCharacter H Δ μ))
      (Polynomial.aeval (0 : K)) (eval_character H Δ μ))

/-- Evaluation is onto because every scalar has a constant polynomial lift. -/
theorem evaluate_surjective : Function.Surjective (evaluate H Δ μ) :=
  (Verma.inducedBorelEquiv H Δ μ).surjective.comp
    (CoefficientInduction.specialize_surjective _ _ _ _ _ (fun a => ⟨Polynomial.C a, by simp⟩))

/-- Exactness of multiplication by T followed by evaluation at zero. -/
theorem polynomial_X_exact :
    Function.Exact (fun p : Polynomial K => Polynomial.X * p) (Polynomial.aeval (0 : K)) := by
  intro p
  change Polynomial.aeval (0 : K) p = 0 ↔ ∃ q, Polynomial.X * q = p
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
  change p.coeff 0 = 0 ↔ ∃ q, Polynomial.X * q = p
  rw [← Polynomial.X_dvd_iff]
  exact ⟨fun ⟨q,hq⟩ => ⟨q,hq.symm⟩, fun ⟨q,hq⟩ => ⟨q,hq.symm⟩⟩

/-- The complete kernel of evaluation is exactly T times the deformed module. -/
theorem evaluate_eq_zero_iff (x : PolynomialSpace H Δ μ) :
    evaluate H Δ μ x = 0 ↔ ∃ y, (Polynomial.X : Polynomial K) • y = x := by
  change (Verma.inducedBorelEquiv H Δ μ) (CoefficientInduction.specialize _ _ _ _ _ x) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  exact CoefficientInduction.specialize_eq_zero_iff
    (PBW.envelopingMap (nNeg H Δ).incl) (PBW.envelopingMap (bPos H Δ).incl)
    (Enveloping.negativeBorelPBWEquiv H Δ) (Enveloping.negativeBorelPBWEquiv_tmul H Δ)
    _ _ _ _ Polynomial.X (polynomial_X_exact (K := K)) x

/-- The reduction submodule is the actual range of multiplication by T. -/
def tMultiples : Submodule (UniversalEnvelopingAlgebra K L) (PolynomialSpace H Δ μ) :=
  LinearMap.range (CoefficientInduction.coefficientMap (PBW.envelopingMap (bPos H Δ).incl)
    (character H Δ μ (Polynomial.X : Polynomial K)) Polynomial.X)

/-- Its underlying set consists of precisely the scalar multiples T y. -/
theorem mem_tMultiples (x : PolynomialSpace H Δ μ) :
    x ∈ tMultiples H Δ μ ↔ ∃ y, (Polynomial.X : Polynomial K) • y = x := by
  change (∃ y, CoefficientInduction.coefficientMap _ _ Polynomial.X y = x) ↔ _
  simp only [← CoefficientInduction.coefficient_smul (PBW.envelopingMap (nNeg H Δ).incl)
    (PBW.envelopingMap (bPos H Δ).incl) (Enveloping.negativeBorelPBWEquiv H Δ)
    (Enveloping.negativeBorelPBWEquiv_tmul H Δ)]

theorem ker_evaluate : LinearMap.ker (evaluate H Δ μ) = tMultiples H Δ μ := by
  ext x
  exact (evaluate_eq_zero_iff H Δ μ x).trans (mem_tMultiples H Δ μ x).symm

/-- Actual T reduction is the original Verma module, as an enveloping module. -/
def reductionEquiv :
    (PolynomialSpace H Δ μ ⧸ tMultiples H Δ μ) ≃ₗ[UniversalEnvelopingAlgebra K L]
      Verma.Space H Δ μ :=
  (Submodule.quotEquivOfEq _ _ (ker_evaluate H Δ μ).symm).trans
    ((evaluate H Δ μ).quotKerEquivOfSurjective (evaluate_surjective H Δ μ))

end BGG.Jantzen.Deformation

