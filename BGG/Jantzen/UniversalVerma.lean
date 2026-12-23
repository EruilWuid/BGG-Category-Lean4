import BGG.Jantzen.CoefficientVermaCenter
import BGG.Center.GenericCentralSeparation

/-! Universal polynomial highest-weight displacement and actual generic central separation. -/

noncomputable section

namespace BGG.Jantzen.UniversalVerma

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular CoefficientVerma
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "Λ" => H →ₗ[K] K
local notation "U" => UniversalEnvelopingAlgebra K L

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

/-- The actual weight with an independent parameter for every simple coroot coordinate. -/
def parameterWeight (μ : Λ) : H →ₗ[K] A :=
  (Algebra.linearMap K A).comp μ + Center.cartanPolynomialGenerator H Δ

/-- Actual Verma induction at the universal Cartan displacement. -/
abbrev Space (μ : Λ) := CoefficientVerma.Space H Δ (parameterWeight H Δ μ)

/-- Substituting a scalar weight for the independent parameters. -/
def parameterEvaluation (η : Λ) : A →ₐ[K] K := MvPolynomial.aeval (Center.weightCoordinates H Δ η)

theorem parameterEvaluation_weight (μ η : Λ) :
    (parameterEvaluation H Δ η).toLinearMap.comp (parameterWeight H Δ μ) = μ+η := by
  apply LinearMap.ext
  intro h
  change parameterEvaluation H Δ η (algebraMap K A (μ h)+Center.cartanPolynomialGenerator H Δ h) = μ h+η h
  rw [map_add,AlgHom.commutes,Algebra.algebraMap_self_apply,parameterEvaluation,Center.eval_cartanPolynomialGenerator]

/-- Universal coefficient specialization gives an actual highest-weight map at the displaced weight. -/
def specialize (μ η : Λ) : Space H Δ μ →ₗ[U] CoefficientVerma.Space H Δ (μ+η) := by
  rw [← parameterEvaluation_weight H Δ μ η]
  exact CoefficientVerma.specialize H Δ (parameterWeight H Δ μ) (parameterEvaluation H Δ η)

/-- The actual center acts through this polynomial Harish-Chandra character. -/
def centralCharacter (μ : Λ) : Subalgebra.center K U →ₐ[K] A :=
  (CoefficientVerma.cartanEvaluation H Δ (parameterWeight H Δ μ)).comp (Center.harishChandraHom H Δ)

theorem central_smul (μ : Λ) (z : Subalgebra.center K U) (v : Space H Δ μ) :
    z.val • v = centralCharacter H Δ μ z • v :=
  CoefficientVerma.central_smul H Δ (parameterWeight H Δ μ) z v

theorem parameterEvaluation_centralCharacter (μ η : Λ) (z : Subalgebra.center K U) :
    parameterEvaluation H Δ η (centralCharacter H Δ μ z) = Center.centralCharacter H Δ (μ+η) z := by
  have hc : (parameterEvaluation H Δ η).comp (CoefficientVerma.cartanEvaluation H Δ (parameterWeight H Δ μ)) =
      Center.cartanEvaluation H Δ (μ+η) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext h
    simp only [LieHom.comp_apply,AlgHom.toLieHom_apply,AlgHom.comp_apply,CoefficientVerma.cartanEvaluation,
      UniversalEnvelopingAlgebra.lift_ι_apply,Center.cartanEvaluation_iota]
    change parameterEvaluation H Δ η (parameterWeight H Δ μ h) = (μ+η) h
    exact LinearMap.congr_fun (parameterEvaluation_weight H Δ μ η) h
  exact AlgHom.congr_fun hc (Center.harishChandraHom H Δ z)

/-- Distinct base weights have distinct universal central characters. -/
theorem centralCharacter_injective : Function.Injective (centralCharacter H Δ) := by
  intro μ ν h
  by_contra hne
  obtain ⟨t,z,hz⟩ := Center.exists_rho_shift_distinguishing_central_character H Δ μ ν hne
  have he := congrArg (fun c : Subalgebra.center K U →ₐ[K] A => parameterEvaluation H Δ (t • Center.rho H Δ) (c z)) h
  rw [parameterEvaluation_centralCharacter,parameterEvaluation_centralCharacter] at he
  exact hz he

/-- Polynomially linear enveloping intertwiners between different universal weights vanish. -/
theorem hom_eq_zero {μ ν : Λ} (hne : μ ≠ ν) (f : Space H Δ μ →ₗ[A] Space H Δ ν)
    (hf : ∀ a : U, ∀ v : Space H Δ μ, f (a • v) = a • f v) : f = 0 := by
  obtain ⟨z,hz⟩ : ∃ z : Subalgebra.center K U, centralCharacter H Δ μ z ≠ centralCharacter H Δ ν z := by
    by_contra! he
    exact hne (centralCharacter_injective H Δ (AlgHom.ext he))
  apply LinearMap.ext
  intro v
  have he := hf z.val v
  rw [central_smul H Δ μ,map_smul,central_smul H Δ ν] at he
  have h : (centralCharacter H Δ μ z-centralCharacter H Δ ν z) • f v = 0 := by
    calc
      _ = centralCharacter H Δ μ z • f v - centralCharacter H Δ ν z • f v := sub_smul _ _ _
      _ = 0 := sub_eq_zero.mpr he
  apply (monomialBasis H Δ (parameterWeight H Δ ν)).repr.injective
  apply Finsupp.ext
  intro j
  have hq := congrArg (fun x : Space H Δ ν => (monomialBasis H Δ (parameterWeight H Δ ν)).repr x j) h
  rw [map_smul,Finsupp.smul_apply,map_zero,Finsupp.zero_apply,smul_eq_mul] at hq
  change (monomialBasis H Δ (parameterWeight H Δ ν)).repr (f v) j = 0
  exact (mul_eq_zero.mp hq).resolve_left (sub_ne_zero.mpr hz)

end BGG.Jantzen.UniversalVerma
