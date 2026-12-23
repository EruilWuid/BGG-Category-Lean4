import BGG.Jantzen.UniversalVerma
import BGG.Weight.WeylGraphAlgebra

/-! The central characters of a universally displaced dot orbit give actual Weyl graph tuples. -/

noncomputable section

namespace BGG.Jantzen.UniversalVerma

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular
open Center.WeylReflectionPolynomial Center.WeylDimensionAlternant
open scoped TensorProduct

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "Λ" => H →ₗ[K] K
local notation "G" => weylGraphAlgebra H Δ
local notation "F" => weylAlgebraAction H Δ
local notation "ℓ" => Center.cartanPolynomialGenerator H Δ
local notation "U" => UniversalEnvelopingAlgebra K L

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

/-- The polynomial substitution by a Weyl element evaluates at the inverse-transformed parameter. -/
theorem parameterEvaluation_weylAction (w : W) (η : Λ) (p : A) :
    parameterEvaluation H Δ η (F w p) = parameterEvaluation H Δ ((w⁻¹).val.weightEquiv η) p := by
  have h : (parameterEvaluation H Δ η).comp (F w) = parameterEvaluation H Δ ((w⁻¹).val.weightEquiv η) := by
    apply MvPolynomial.algHom_ext
    intro i
    let h := Center.cartanBasis H Δ i
    have hi : ℓ h = MvPolynomial.X i := Basis.constr_basis _ _ _ _
    rw [← hi,AlgHom.comp_apply,weylAlgebraAction_apply,action_cartanGenerator,
      parameterEvaluation,parameterEvaluation,Center.eval_cartanPolynomialGenerator,Center.eval_cartanPolynomialGenerator]
    exact ((w⁻¹).val.toLinearMap_weightEquiv η h).symm
  exact AlgHom.congr_fun h p

theorem dotAction_add_inverse_parameter (w : W) (μ η : Λ) :
    Center.dotAction H Δ w.val (μ+(w⁻¹).val.weightEquiv η) = Center.dotAction H Δ w.val μ+η := by
  have he : w.val.weightEquiv ((w⁻¹).val.weightEquiv η) = η := by
    change w • (w⁻¹ • η) = η
    rw [← mul_smul,mul_inv_cancel,one_smul]
  unfold Center.dotAction
  rw [show μ+(w⁻¹).val.weightEquiv η+Center.rho H Δ = μ+Center.rho H Δ+(w⁻¹).val.weightEquiv η by abel,
    map_add,he]
  abel

/-- For a whole dot orbit, actual universal central scalar polynomials are Weyl transforms of one polynomial. -/
theorem centralCharacter_dotAction (μ : Λ) (w : W) (z : Subalgebra.center K U) :
    F w (centralCharacter H Δ μ z) = centralCharacter H Δ (Center.dotAction H Δ w.val μ) z := by
  have he (η : Λ) : parameterEvaluation H Δ η (F w (centralCharacter H Δ μ z)) =
      parameterEvaluation H Δ η (centralCharacter H Δ (Center.dotAction H Δ w.val μ) z) := by
    rw [parameterEvaluation_weylAction,parameterEvaluation_centralCharacter,parameterEvaluation_centralCharacter,
      ← dotAction_add_inverse_parameter H Δ w μ η]
    exact (Center.centralCharacter_dotAction H Δ (toSimple H Δ w)
      (μ+(w⁻¹).val.weightEquiv η) z).symm
  apply MvPolynomial.funext
  intro x
  let η : Λ := (Center.cartanBasis H Δ).constr K x
  have hη : Center.weightCoordinates H Δ η = x := by
    funext i
    exact Basis.constr_basis _ _ _ _
  have h := he η
  unfold parameterEvaluation at h
  rw [hη] at h
  simpa only [MvPolynomial.aeval_eq_eval] using h

/-- The actual central scalar family of all universally displaced Verma modules belongs to the Weyl root graph algebra. -/
theorem centralCharacterTuple_mem_graph (μ : Λ) (z : Subalgebra.center K U) :
    (fun w : W => centralCharacter H Δ (Center.dotAction H Δ w.val μ) z) ∈ G := by
  have e : (fun w : W => centralCharacter H Δ (Center.dotAction H Δ w.val μ) z) =
      fun w : W => F w (centralCharacter H Δ μ z) := by
    funext w
    exact (centralCharacter_dotAction H Δ μ w z).symm
  rw [e]
  exact orbitTuple_mem_graph H Δ _

/-- As an element of the actual graph algebra, the central tuple has a pure characteristic-tensor preimage. -/
theorem centralCharacterTuple_eq_characteristic (μ : Λ) (z : Subalgebra.center K U) :
    (⟨fun w : W => centralCharacter H Δ (Center.dotAction H Δ w.val μ) z,
      centralCharacterTuple_mem_graph H Δ μ z⟩ : G) =
      graphCharacteristic H Δ ((1:A) ⊗ₜ[ordinaryInvariants H Δ] centralCharacter H Δ μ z) := by
  apply Subtype.ext
  funext w
  rw [graphCharacteristic_tmul,one_mul]
  exact (centralCharacter_dotAction H Δ μ w z).symm

end BGG.Jantzen.UniversalVerma
