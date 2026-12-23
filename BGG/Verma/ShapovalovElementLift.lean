import BGG.Verma.UniversalVermaAction

/-! Lifting finite polynomial families to actual elements of the lower Borel enveloping algebra. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UH" => UniversalEnvelopingAlgebra K H
local notation "UB" => UniversalEnvelopingAlgebra K (bNeg H Δ)
local notation "P" => MvPolynomial Δ.support K

/-- The negative nilpotent algebra is contained in the actual lower Borel. -/
def negativeToLowerBorel : nNeg H Δ →ₗ⁅K⁆ bNeg H Δ :=
  LieSubalgebra.inclusion (by
    intro x hx
    change x ∈ H.toSubmodule ⊔ (nNeg H Δ).toSubmodule
    exact Submodule.mem_sup_right hx)

/-- The Cartan algebra is contained in the actual lower Borel. -/
def cartanToLowerBorel : H →ₗ⁅K⁆ bNeg H Δ :=
  LieSubalgebra.inclusion (by
    intro x hx
    change x ∈ H.toSubmodule ⊔ (nNeg H Δ).toSubmodule
    exact Submodule.mem_sup_left hx)

/-- Composing the negative inclusion through the lower Borel is the usual inclusion. -/
theorem enveloping_negativeToLowerBorel (u : UN) :
    envelopingMap (bNeg H Δ).incl (envelopingMap (negativeToLowerBorel H Δ) u) =
      envelopingMap (nNeg H Δ).incl u := by
  have he : (envelopingMap (bNeg H Δ).incl).comp (envelopingMap (negativeToLowerBorel H Δ)) =
      envelopingMap (nNeg H Δ).incl := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    change envelopingMap (bNeg H Δ).incl (envelopingMap (negativeToLowerBorel H Δ)
      (UniversalEnvelopingAlgebra.ι K x)) = envelopingMap (nNeg H Δ).incl (UniversalEnvelopingAlgebra.ι K x)
    simp only [envelopingMap_iota]
    rfl
  exact AlgHom.congr_fun he u

/-- Composing the Cartan inclusion through the lower Borel is the usual inclusion. -/
theorem enveloping_cartanToLowerBorel (u : UH) :
    envelopingMap (bNeg H Δ).incl (envelopingMap (cartanToLowerBorel H Δ) u) =
      envelopingMap H.incl u := by
  have he : (envelopingMap (bNeg H Δ).incl).comp (envelopingMap (cartanToLowerBorel H Δ)) =
      envelopingMap H.incl := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    change envelopingMap (bNeg H Δ).incl (envelopingMap (cartanToLowerBorel H Δ)
      (UniversalEnvelopingAlgebra.ι K x)) = envelopingMap H.incl (UniversalEnvelopingAlgebra.ι K x)
    simp only [envelopingMap_iota]
    rfl
  exact AlgHom.congr_fun he u

/-- Cartan enveloping elements act on the actual generator by their weight evaluation. -/
theorem cartanEnveloping_smul_generator (lam : H →ₗ[K] K) (u : UH) :
    envelopingMap H.incl u • generator H Δ lam =
      Center.cartanEvaluation H Δ lam u • generator H Δ lam := by
  induction u using BGG.enveloping_induction with
  | hscalar r => simp [AlgHom.commutes]
  | hlie h =>
    rw [envelopingMap_iota, Center.cartanEvaluation_iota]
    exact HighestWeightQuotient.cartan_generator H (nPos H Δ) lam h
  | hmul a b ha hb =>
    rw [map_mul, mul_smul, hb, smul_comm, ha, ← mul_smul, map_mul, mul_comm]
  | hadd a b ha hb => simp only [map_add, add_smul, ha, hb]

/-- The actual Cartan lift of a polynomial evaluates back to that polynomial. -/
theorem cartanPolynomialInverse_evaluation (lam : H →ₗ[K] K) (p : P) :
    Center.cartanEvaluation H Δ lam (Center.cartanPolynomialInverse H Δ p) =
      MvPolynomial.aeval (fun i => lam ((generatorBasis H Δ).h' i)) p := by
  rw [← Center.eval_cartanPolynomial]
  have he : Center.cartanPolynomial H Δ (Center.cartanPolynomialInverse H Δ p) = p :=
    (Center.cartanPolynomialEquiv H Δ).apply_symm_apply p
  rw [he]

/-- A finite polynomial family has a concrete lower-Borel enveloping lift. -/
def polynomialFamilyLowerBorel {ι : Type*} (S : Finset ι) (u : ι → UN) (p : ι → P) : UB :=
  ∑ i ∈ S, envelopingMap (negativeToLowerBorel H Δ) (u i) *
    envelopingMap (cartanToLowerBorel H Δ) (Center.cartanPolynomialInverse H Δ (p i))

/-- The lift has exactly the required negative PBW specialization in every actual Verma module. -/
theorem polynomialFamilyLowerBorel_specialize {ι : Type*} (S : Finset ι)
    (u : ι → UN) (p : ι → P) (lam : H →ₗ[K] K) :
    pbwEquiv H Δ lam
      (envelopingMap (bNeg H Δ).incl (polynomialFamilyLowerBorel H Δ S u p) • generator H Δ lam) =
      ∑ i ∈ S, (MvPolynomial.aeval (fun j => lam ((generatorBasis H Δ).h' j)) (p i)) • u i := by
  simp only [polynomialFamilyLowerBorel, map_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul, enveloping_negativeToLowerBorel, enveloping_cartanToLowerBorel,
    mul_smul, cartanEnveloping_smul_generator, cartanPolynomialInverse_evaluation,
    smul_comm, map_smul, ← pbwEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- A common polynomial factor becomes a right-hand Cartan factor in the lower Borel. -/
theorem polynomialFamilyLowerBorel_right_factor {ι : Type*} (S : Finset ι)
    (u : ι → UN) (p : ι → P) (q : P) (hp : ∀ i ∈ S, q ∣ p i) :
    ∃ theta : UB, polynomialFamilyLowerBorel H Δ S u p =
      theta * envelopingMap (cartanToLowerBorel H Δ) (Center.cartanPolynomialInverse H Δ q) := by
  classical
  let c : ι → P := fun i => if hi : i ∈ S then (hp i hi).choose else 0
  have hc (i : ι) (hi : i ∈ S) : p i = c i * q := by
    dsimp only [c]
    rw [dite_eq_left hi, mul_comm]
    exact (hp i hi).choose_spec
  refine ⟨polynomialFamilyLowerBorel H Δ S u c, ?_⟩
  simp only [polynomialFamilyLowerBorel, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hc i hi, map_mul, map_mul, mul_assoc]

end BGG.Verma






