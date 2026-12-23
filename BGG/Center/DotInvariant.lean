import BGG.Center.SimpleReflection
import Mathlib.Algebra.MvPolynomial.Funext

/-! Polynomial continuation from integral simple-root walls to all highest weights. -/
noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling MvPolynomial
open BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The actual simple-coroot basis of the Cartan. -/
def cartanBasis : Module.Basis Δ.support K H :=
  (Module.Basis.span (generatorBasis H Δ).linInd).map
    (LinearEquiv.ofEq _ _ (generatorBasis H Δ).coe_cartan_eq_span).symm

@[simp] theorem cartanBasis_apply (i : Δ.support) :
    cartanBasis H Δ i = (generatorBasis H Δ).h' i := by
  apply Subtype.ext
  simp [cartanBasis, LieAlgebra.Basis.h']
  rfl

/-- Linear coordinate polynomials on the simple-coroot basis. -/
def cartanPolynomialGenerator : H →ₗ[K] MvPolynomial Δ.support K :=
  (cartanBasis H Δ).constr K MvPolynomial.X

def cartanPolynomialLie : H →ₗ⁅K⁆ MvPolynomial Δ.support K where
  __ := cartanPolynomialGenerator H Δ
  map_lie' {x y} := by
    let := (generatorBasis H Δ).isLieAbelian_cartan
    change cartanPolynomialGenerator H Δ ⁅x,y⁆ =
      ⁅cartanPolynomialGenerator H Δ x, cartanPolynomialGenerator H Δ y⁆
    rw [trivial_lie_zero H H, map_zero]
    simp [Ring.lie_def, mul_comm]

/-- The symmetric Cartan coordinates, constructed by the enveloping universal property. -/
def cartanPolynomial : UniversalEnvelopingAlgebra K H →ₐ[K] MvPolynomial Δ.support K :=
  UniversalEnvelopingAlgebra.lift K (cartanPolynomialLie H Δ)

@[simp] theorem cartanPolynomial_iota (h : H) :
    cartanPolynomial H Δ (UniversalEnvelopingAlgebra.ι K h) = cartanPolynomialGenerator H Δ h :=
  UniversalEnvelopingAlgebra.lift_ι_apply _ _ _

/-- These polynomial coordinates evaluate at every Cartan weight as expected. -/
theorem eval_cartanPolynomial (μ : H →ₗ[K] K) (a : UniversalEnvelopingAlgebra K H) :
    MvPolynomial.aeval (fun i => μ ((generatorBasis H Δ).h' i)) (cartanPolynomial H Δ a) =
      cartanEvaluation H Δ μ a := by
  have he : (MvPolynomial.aeval (fun i => μ ((generatorBasis H Δ).h' i))).toLinearMap.comp
      (cartanPolynomialGenerator H Δ) = μ := by
    apply (cartanBasis H Δ).ext
    intro i
    change MvPolynomial.aeval (fun j => μ ((generatorBasis H Δ).h' j))
      ((cartanBasis H Δ).constr K MvPolynomial.X (cartanBasis H Δ i)) = μ (cartanBasis H Δ i)
    rw [Module.Basis.constr_basis]
    simp
  induction a using BGG.enveloping_induction with
  | hscalar r => simp only [AlgHom.commutes]
  | hlie x =>
    rw [cartanPolynomial_iota, cartanEvaluation_iota]
    exact LinearMap.congr_fun he x
  | hmul a b ha hb => simp only [map_mul, ha, hb]
  | hadd a b ha hb => simp only [map_add, ha, hb]

/-- Polynomial function of the highest weight giving a fixed central element's character. -/
def centralPolynomial (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    MvPolynomial Δ.support K := cartanPolynomial H Δ (harishChandraHom H Δ z)

@[simp] theorem eval_centralPolynomial (μ : H →ₗ[K] K)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    MvPolynomial.aeval (fun i => μ ((generatorBasis H Δ).h' i)) (centralPolynomial H Δ z) =
      centralCharacter H Δ μ z := eval_cartanPolynomial H Δ μ _

/-- Simple dot reflection of a weight, in the intrinsic root/coroot coordinates. -/
def simpleDotWeight (i : Δ.support) (μ : H →ₗ[K] K) : H →ₗ[K] K :=
  μ - (μ ((generatorBasis H Δ).h' i) + 1) • (generatorBasis H Δ).baseSupp i

/-- The corresponding affine substitution on Cartan polynomials. -/
def simpleDotSubstitution (i : Δ.support) :
    MvPolynomial Δ.support K →ₐ[K] MvPolynomial Δ.support K :=
  MvPolynomial.aeval (fun j => MvPolynomial.X j -
    (MvPolynomial.X i + 1) * MvPolynomial.C ((generatorBasis H Δ).A i j : K))

theorem eval_simpleDotSubstitution (i : Δ.support) (x : Δ.support → K)
    (p : MvPolynomial Δ.support K) :
    MvPolynomial.aeval x (simpleDotSubstitution H Δ i p) =
      MvPolynomial.aeval (fun j => x j - (x i+1)*((generatorBasis H Δ).A i j : K)) p := by
  have he : (MvPolynomial.aeval x).comp (simpleDotSubstitution H Δ i) =
      MvPolynomial.aeval (fun j => x j - (x i+1)*((generatorBasis H Δ).A i j : K)) := by
    ext j
    simp [simpleDotSubstitution]
  exact DFunLike.congr_fun he p

theorem simpleDotWeight_apply_coroot (i j : Δ.support) (μ : H →ₗ[K] K) :
    simpleDotWeight H Δ i μ ((generatorBasis H Δ).h' j) =
      μ ((generatorBasis H Δ).h' j) - (μ ((generatorBasis H Δ).h' i)+1)*
        ((generatorBasis H Δ).A i j : K) := by
  simp [simpleDotWeight, (generatorBasis H Δ).baseSupp_apply_h']

/-- The Harish-Chandra polynomial is fixed by every simple dot reflection. -/
theorem centralPolynomial_simpleDotSubstitution (i : Δ.support)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    simpleDotSubstitution H Δ i (centralPolynomial H Δ z) = centralPolynomial H Δ z := by
  apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → K))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
  intro x hx
  let μ : H →ₗ[K] K := (cartanBasis H Δ).constr K x
  have hμ (j : Δ.support) : μ ((generatorBasis H Δ).h' j) = x j := by
    rw [← cartanBasis_apply]
    exact Module.Basis.constr_basis _ _ _ _
  obtain ⟨n, hn⟩ := hx i (Set.mem_univ i)
  have hi : μ ((generatorBasis H Δ).h' i) = (n : K) := (hμ i).trans hn.symm
  change MvPolynomial.aeval x _ = MvPolynomial.aeval x _
  rw [eval_simpleDotSubstitution]
  have hν : (fun j => x j - (x i+1)*((generatorBasis H Δ).A i j : K)) =
      (fun j => simpleDotWeight H Δ i μ ((generatorBasis H Δ).h' j)) := by
    funext j
    rw [simpleDotWeight_apply_coroot, hμ, hμ]
  rw [hν, eval_centralPolynomial]
  rw [show x = (fun j => μ ((generatorBasis H Δ).h' j)) from funext (fun j => (hμ j).symm),
    eval_centralPolynomial]
  have he := centralCharacter_simple_integral H Δ μ i n hi z
  simpa [simpleDotWeight, hi, Nat.cast_add, Nat.cast_one] using he.symm

/-- Central characters are unchanged by simple dot reflections at arbitrary weights. -/
theorem centralCharacter_simpleDotWeight (i : Δ.support) (μ : H →ₗ[K] K)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    centralCharacter H Δ (simpleDotWeight H Δ i μ) z = centralCharacter H Δ μ z := by
  have he := congrArg (MvPolynomial.aeval (fun j => μ ((generatorBasis H Δ).h' j)))
    (centralPolynomial_simpleDotSubstitution H Δ i z)
  rw [eval_simpleDotSubstitution] at he
  simpa only [← simpleDotWeight_apply_coroot, eval_centralPolynomial] using he

end BGG.Center



