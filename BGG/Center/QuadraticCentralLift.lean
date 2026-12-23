import BGG.Center.Surjective
import BGG.Center.QuadraticSlope
import BGG.Jantzen.DeformationCentralCharacter

/-! An actual central HC lift of the shifted coroot-square polynomial, and its
first-order character difference over any coefficient algebra. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "UH" => UniversalEnvelopingAlgebra K H
local notation "U" => UniversalEnvelopingAlgebra K L

/-- The actual Cartan enveloping element whose weight evaluation is q(lambda+rho). -/
def quadraticHCElement : UH :=
  ∑ a : H.root, (UniversalEnvelopingAlgebra.ι K ((rootSystem H).coroot a) +
    algebraMap K UH (rho H Δ ((rootSystem H).coroot a)))^2

/-- Scalar evaluation of the actual shifted Cartan quadratic. -/
theorem quadraticHCElement_eval (μ : H →ₗ[K] K) :
    cartanEvaluation H Δ μ (quadraticHCElement H Δ) = quadraticValue H (μ+rho H Δ) := by
  simp only [quadraticHCElement, map_sum, map_pow, map_add, cartanEvaluation_iota,
    AlgHom.commutes, Algebra.algebraMap_self_apply, quadraticValue_apply, LinearMap.add_apply]

/-- The shifted quadratic is actually fixed by every simple dot substitution. -/
theorem quadraticHCPolynomial_invariant (i : Δ.support) :
    simpleDotSubstitution H Δ i (cartanPolynomial H Δ (quadraticHCElement H Δ)) =
      cartanPolynomial H Δ (quadraticHCElement H Δ) := by
  apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → K))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
  intro x hx
  let μ : H →ₗ[K] K := (cartanBasis H Δ).constr K x
  have hμ (j : Δ.support) : μ ((generatorBasis H Δ).h' j) = x j := by
    rw [← cartanBasis_apply]
    exact Module.Basis.constr_basis _ _ _ _
  change MvPolynomial.aeval x _ = MvPolynomial.aeval x _
  rw [eval_simpleDotSubstitution]
  have hν : (fun j => x j - (x i+1)*((generatorBasis H Δ).A i j : K)) =
      (fun j => simpleDotWeight H Δ i μ ((generatorBasis H Δ).h' j)) := by
    funext j
    rw [simpleDotWeight_apply_coroot, hμ, hμ]
  rw [hν, eval_cartanPolynomial,
    show x = (fun j => μ ((generatorBasis H Δ).h' j)) from funext (fun j => (hμ j).symm),
    eval_cartanPolynomial, quadraticHCElement_eval, quadraticHCElement_eval]
  exact quadraticValue_simpleDot_shift H Δ i μ

/-- The full proved HC surjectivity supplies a genuine central preimage. -/
theorem exists_quadraticCentralLift : ∃ z : Subalgebra.center K U,
    harishChandraProjection H Δ z.val = quadraticHCElement H Δ := by
  let p : dotInvariantPolynomials H Δ :=
    ⟨cartanPolynomial H Δ (quadraticHCElement H Δ), quadraticHCPolynomial_invariant H Δ⟩
  obtain ⟨z,hz⟩ := harishChandraInvariantHom_surjective H Δ p
  refine ⟨z,?_⟩
  apply (cartanPolynomialEquiv H Δ).injective
  exact congrArg Subtype.val hz

/-- A selected actual central element, without a new centrality axiom. -/
def quadraticCentralLift : Subalgebra.center K U := (exists_quadraticCentralLift H Δ).choose

@[simp] theorem quadraticCentralLift_hc :
    harishChandraProjection H Δ (quadraticCentralLift H Δ).val = quadraticHCElement H Δ :=
  (exists_quadraticCentralLift H Δ).choose_spec

variable {A : Type*} [CommRing A] [Algebra K A]

/-- The character of the selected central element is its actual shifted quadratic evaluation. -/
theorem quadraticCentralLift_deformed_eval (μ : H →ₗ[K] K) (t : A) :
    Jantzen.Deformation.cartanEvaluation H Δ μ t
      (harishChandraProjection H Δ (quadraticCentralLift H Δ).val) =
      ∑ a : H.root, (algebraMap K A ((μ+rho H Δ) ((rootSystem H).coroot a)) +
        t * algebraMap K A (rho H Δ ((rootSystem H).coroot a)))^2 := by
  rw [quadraticCentralLift_hc]
  simp only [quadraticHCElement, map_sum, map_pow, map_add,
    Jantzen.Deformation.cartanEvaluation_iota, Jantzen.Deformation.weight_apply,
    AlgHom.commutes, LinearMap.add_apply]
  apply Finset.sum_congr rfl
  intro a ha
  ring

/-- The t-squared terms cancel exactly. This identity holds over any coefficient
algebra and does not assume either original weight has a particular central character. -/
theorem quadraticCentralLift_deformed_difference (μ ν : H →ₗ[K] K) (t : A) :
    Jantzen.Deformation.cartanEvaluation H Δ μ t
        (harishChandraProjection H Δ (quadraticCentralLift H Δ).val) -
      Jantzen.Deformation.cartanEvaluation H Δ ν t
        (harishChandraProjection H Δ (quadraticCentralLift H Δ).val) =
      algebraMap K A (quadraticValue H (μ+rho H Δ)-quadraticValue H (ν+rho H Δ)) +
        t * algebraMap K A (2 * quadraticPolar H (μ-ν) (rho H Δ)) := by
  rw [quadraticCentralLift_deformed_eval, quadraticCentralLift_deformed_eval]
  simp only [quadraticValue_apply, quadraticPolar_apply, map_sub, map_sum, map_pow,
    map_mul, map_ofNat, LinearMap.add_apply, LinearMap.sub_apply, map_add]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  ring

end BGG.Center

