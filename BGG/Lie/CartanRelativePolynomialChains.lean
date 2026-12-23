import BGG.Lie.CartanRelativeChainCoordinates
import BGG.Lie.CartanRelativeLeadingMultiplication
import BGG.Lie.PolynomialKoszulFiltration

/-! Polynomial exterior coordinates on the actual relative chain and the filtration of its generators. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW BGG.PolynomialKoszul
open RelativeWeightProjective
open scoped ModuleCat.Algebra TensorProduct DirectSum Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "I[" n "]" => ProjectiveTermIndex H n
local notation "Q[" n "]" => (⋀[K]^n (Space H))
local notation "C[" n "]" => projectiveTerm H Δ n
local notation "m" => finrank K (nNeg H Δ) + finrank K (nPos H Δ)
local notation "A" => MvPolynomial (Fin m) K
local notation "E[" n "]" => (A ⊗[K] Q[n])
local notation "B" => cartanLastBasis H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

/-- Chart taking root PBW coefficients of an actual relative chain to polynomials. -/
def polynomialChainCoordinates (n : ℕ) : (C[n]).obj ≃ₗ[K] E[n] :=
  (chainRootCoordinates H Δ n).trans
    (TensorProduct.congr (rootPolynomialCoordinates H Δ) (LinearEquiv.refl K Q[n]))

theorem polynomialChainCoordinates_symm_tmul (n : ℕ) (p : A) (v : Q[n]) :
    (polynomialChainCoordinates H Δ n).symm (p ⊗ₜ[K] v) =
      rootMultiplication H Δ ((rootPolynomialCoordinates H Δ).symm p) • universalCochain H Δ n v := by
  change fromRootCoordinates H Δ n
    ((TensorProduct.congr (rootPolynomialCoordinates H Δ) (LinearEquiv.refl K Q[n])).symm (p ⊗ₜ[K] v)) = _
  rw [TensorProduct.congr_symm_tmul,fromRootCoordinates_tmul]
  rfl

/-- Coordinates of a coefficient acting on the universal cochain at an exterior weight vector. -/
theorem polynomialChainCoordinates_action_basis (n : ℕ) (a : U) (i : Fin (finrank K Q[n])) :
    polynomialChainCoordinates H Δ n (a • universalCochain H Δ n (exteriorBasis H Δ n i)) =
      rootPolynomialProjection H Δ (exteriorWeight H Δ n i) a ⊗ₜ[K] exteriorBasis H Δ n i := by
  rw [universalCochain_on_basis]
  let X (j : I[n]) := weightProjective H Δ (exteriorWeight H Δ n j.down)
  let k := (directSumι H X (ULift.up i)).hom.hom
  let g := weightGenerator H Δ (exteriorWeight H Δ n i)
  change polynomialChainCoordinates H Δ n (a • k g) = _
  rw [← k.map_smul]
  change TensorProduct.congr (rootPolynomialCoordinates H Δ) (LinearEquiv.refl K Q[n])
    (toRootCoordinates H Δ n ((directSumι H X (ULift.up i)).hom.hom (a • g))) = _
  rw [toRootCoordinates_lof,TensorProduct.congr_tmul,LinearEquiv.refl_apply]
  exact congrArg (fun p : A => p ⊗ₜ[K] exteriorBasis H Δ n i)
    (congrArg (rootPolynomialCoordinates H Δ) (weightCoordinates_enveloping_generator H Δ
      (exteriorWeight H Δ n i) a))

/-- Cartan evaluation bounds the coefficients on arbitrary relative exterior vectors. -/
theorem polynomialChainCoordinates_action_filtered (n d : ℕ) (a : U) (ha : a ∈ wordFiltration B d)
    (v : Q[n]) : polynomialChainCoordinates H Δ n (a • universalCochain H Δ n v) ∈
      degreeLevel K (Space H) m n d := by
  let f := (polynomialChainCoordinates H Δ n).toLinearMap.comp
    ((Algebra.lsmul K K (C[n]).obj a).comp (universalCochain H Δ n).toLinearMap)
  have h : Submodule.span K (Set.range (exteriorBasis H Δ n)) ≤
      (degreeLevel K (Space H) m n d).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change polynomialChainCoordinates H Δ n (a • universalCochain H Δ n (exteriorBasis H Δ n i)) ∈
      degreeLevel K (Space H) m n d
    rw [polynomialChainCoordinates_action_basis]
    exact tmul_mem_degreeLevel n d (rootPolynomialProjection_filtered H Δ _ d a ha) _
  rw [Basis.span_eq] at h
  exact h Submodule.mem_top

/-- The symbol of the action on a relative exterior vector only uses the Cartan-zero symbol. -/
theorem polynomialChainCoordinates_action_symbol (n d : ℕ) (a : U) (ha : a ∈ wordFiltration B d)
    (v : Q[n]) : coefficientComponent K (Space H) m n d
      (polynomialChainCoordinates H Δ n (a • universalCochain H Δ n v)) =
      zeroCartanVariables H Δ (MvPolynomial.homogeneousComponent d (polynomialCoordinates B a)) ⊗ₜ[K] v := by
  let f := (coefficientComponent K (Space H) m n d).comp
    ((polynomialChainCoordinates H Δ n).toLinearMap.comp
      ((Algebra.lsmul K K (C[n]).obj a).comp (universalCochain H Δ n).toLinearMap))
  let g := TensorProduct.mk K A Q[n]
    (zeroCartanVariables H Δ (MvPolynomial.homogeneousComponent d (polynomialCoordinates B a)))
  have h : f = g := by
    apply (exteriorBasis H Δ n).ext
    intro i
    change coefficientComponent K (Space H) m n d
      (polynomialChainCoordinates H Δ n (a • universalCochain H Δ n (exteriorBasis H Δ n i))) =
      _ ⊗ₜ[K] exteriorBasis H Δ n i
    rw [polynomialChainCoordinates_action_basis]
    change MvPolynomial.homogeneousComponent d (rootPolynomialProjection H Δ (exteriorWeight H Δ n i) a)
      ⊗ₜ[K] exteriorBasis H Δ n i = _
    rw [rootPolynomialProjection_homogeneous H Δ _ d a ha]
  exact LinearMap.congr_fun h v

end BGG.Lie.CartanQuotient
