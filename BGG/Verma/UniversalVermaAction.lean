import BGG.Center.CartanCoordinates
import BGG.Center.VermaCharacterCore

/-! Polynomial parameter dependence of the actual Verma action in negative PBW coordinates. -/
noncomputable section
namespace BGG.Verma
open Module TensorProduct LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "W" => PBW.OrderedWord (finrank K (nNeg H Δ))
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UB" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "P" => MvPolynomial Δ.support K

/-- A fixed coordinate in the actual ordered negative-root PBW basis. -/
def negativeCoefficient (w : W) : UN →ₗ[K] K :=
  (PBW.orderedMonomialBasis (negativeRootBasis H Δ)).coord w

/-- The universal Borel character expressed in actual simple-coroot polynomial coordinates. -/
def borelCharacterPolynomial : UB →ₐ[K] P :=
  (Center.cartanPolynomial H Δ).comp (Center.borelCartanEnveloping H Δ)

/-- Every PBW coefficient of a cyclic Verma action has an explicit universal polynomial. -/
def vermaCoefficientPolynomial (w : W) : U →ₗ[K] P :=
  ((TensorProduct.lid K P).toLinearMap.comp
    (TensorProduct.map (negativeCoefficient H Δ w) (borelCharacterPolynomial H Δ).toLinearMap)).comp
      (Enveloping.negativeBorelPBWEquiv H Δ).symm.toLinearMap

/-- On PBW-factored products the polynomial is the negative coefficient times the Borel character. -/
theorem vermaCoefficientPolynomial_factor (w : W) (x : UN) (y : UB) :
    vermaCoefficientPolynomial H Δ w
      (envelopingMap (nNeg H Δ).incl x * envelopingMap (bPos H Δ).incl y) =
      negativeCoefficient H Δ w x • borelCharacterPolynomial H Δ y := by
  change TensorProduct.lid K P (TensorProduct.map (negativeCoefficient H Δ w)
    (borelCharacterPolynomial H Δ).toLinearMap ((Enveloping.negativeBorelPBWEquiv H Δ).symm
      (envelopingMap (nNeg H Δ).incl x * envelopingMap (bPos H Δ).incl y))) = _
  rw [← Enveloping.negativeBorelPBWEquiv_tmul, LinearEquiv.symm_apply_apply]
  rfl

/-- Polynomial specialization is precisely the coefficient of the actual cyclic Verma vector. -/
theorem vermaCoefficientPolynomial_specialize (lam : H →ₗ[K] K) (w : W) (a : U) :
    MvPolynomial.aeval (fun i => lam ((generatorBasis H Δ).h' i))
      (vermaCoefficientPolynomial H Δ w a) =
      negativeCoefficient H Δ w (pbwEquiv H Δ lam (a • generator H Δ lam)) := by
  obtain ⟨t,rfl⟩ := (Enveloping.negativeBorelPBWEquiv H Δ).surjective a
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Enveloping.negativeBorelPBWEquiv_tmul, vermaCoefficientPolynomial_factor, map_smul]
    change negativeCoefficient H Δ w x •
      MvPolynomial.aeval (fun i => lam ((generatorBasis H Δ).h' i))
        (Center.cartanPolynomial H Δ (Center.borelCartanEnveloping H Δ y)) = _
    rw [Center.eval_cartanPolynomial, Center.cartanEvaluation_borel,
      mul_smul, Center.borelEnveloping_smul_generator, smul_comm, map_smul, map_smul,
      ← pbwEquiv_symm_apply, LinearEquiv.apply_symm_apply]
    exact mul_comm _ _
  | add s t hs ht => simp only [map_add,add_smul,hs,ht]

/-- Fixing an enveloping operator gives polynomial matrix coefficients linear in its input. -/
def vermaActionPolynomial (a : U) (w : W) : UN →ₗ[K] P :=
  (vermaCoefficientPolynomial H Δ w).comp
    ((LinearMap.mulLeft K a).comp (envelopingMap (nNeg H Δ).incl).toLinearMap)

/-- Specialization recovers the complete actual action on an arbitrary negative PBW input. -/
theorem vermaActionPolynomial_specialize (lam : H →ₗ[K] K) (a : U) (w : W) (u : UN) :
    MvPolynomial.aeval (fun i => lam ((generatorBasis H Δ).h' i))
      (vermaActionPolynomial H Δ a w u) =
      negativeCoefficient H Δ w
        (pbwEquiv H Δ lam (a • (pbwEquiv H Δ lam).symm u)) := by
  change MvPolynomial.aeval _ (vermaCoefficientPolynomial H Δ w
    (a * envelopingMap (nNeg H Δ).incl u)) = _
  rw [vermaCoefficientPolynomial_specialize, mul_smul, pbwEquiv_symm_apply]

/-- Only finitely many PBW output coefficients occur, uniformly for all highest weights. -/
theorem vermaCoefficientPolynomial_finite_support (a : U) :
    ∃ S : Finset W, ∀ w ∉ S, vermaCoefficientPolynomial H Δ w a = 0 := by
  classical
  obtain ⟨t,rfl⟩ := (Enveloping.negativeBorelPBWEquiv H Δ).surjective a
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅,by simp⟩
  | tmul x y =>
    refine ⟨((PBW.orderedMonomialBasis (negativeRootBasis H Δ)).repr x).support, ?_⟩
    intro w hw
    rw [Enveloping.negativeBorelPBWEquiv_tmul,vermaCoefficientPolynomial_factor]
    have hz : negativeCoefficient H Δ w x = 0 := by
      simpa only [negativeCoefficient,Module.Basis.coord_apply,Finsupp.mem_support_iff,not_not] using hw
    rw [hz,zero_smul]
  | add s t hs ht =>
    obtain ⟨S,hS⟩ := hs
    obtain ⟨T,hT⟩ := ht
    refine ⟨S ∪ T, ?_⟩
    intro w hw
    have hh : w ∉ S ∧ w ∉ T := by simpa only [Finset.mem_union,not_or] using hw
    rw [map_add,map_add,hS w hh.1,hT w hh.2,add_zero]

end BGG.Verma



