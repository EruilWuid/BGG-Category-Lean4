import BGG.Center.TwistedHarishChandra
import BGG.Weight.WeylPolynomialRootCongruence

/-! Identify the ordinary invariant target of the twisted Harish-Chandra
isomorphism with the invariant polynomial algebra of the actual reflection action. -/
noncomputable section

namespace BGG.Center.WeylReflectionPolynomial.Chevalley

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "R" => ordinaryInvariants H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)


set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

local notation "UH" => UniversalEnvelopingAlgebra K H
local notation "Z" => Subalgebra.center K (UniversalEnvelopingAlgebra K L)
local notation "Wt" => H →ₗ[K] K
local notation "g" => cartanPolynomialGenerator H Δ
local notation "ev" => weightCoordinates H Δ
local notation "F" => weylAlgebraAction H Δ
local notation "C₀" => ordinaryCartanInvariants H Δ


theorem action_evaluation (w : W) (μ : Wt) (p : A) :
    aeval (ev μ) (F w p) = aeval (ev (w⁻¹ • μ)) p := by
  have he : (aeval (ev μ)).comp (F w) = aeval (ev (w⁻¹ • μ)) := by
    ext i
    have hx : (X i : A) = g (cartanBasis H Δ i) := by
      rw [cartanPolynomialGenerator,Basis.constr_basis]
    rw [AlgHom.comp_apply,hx,weylAlgebraAction_apply,action_cartanGenerator,
      eval_cartanPolynomialGenerator,eval_cartanPolynomialGenerator]
    exact ((w⁻¹).val.toLinearMap_weightEquiv μ (cartanBasis H Δ i)).symm
  exact DFunLike.congr_fun he p

theorem coordinate_evaluation (μ : Wt) (x : UH) :
    aeval (ev μ) (cartanPolynomial H Δ x) = cartanEvaluation H Δ μ x := by
  have he : ev μ = fun i => μ ((generatorBasis H Δ).h' i) := by
    funext i
    rw [weightCoordinates,cartanBasis_apply]
  rw [he,eval_cartanPolynomial]

theorem invariant_iff (x : UH) :
    cartanPolynomial H Δ x ∈ (R) ↔ x ∈ C₀ := by
  rw [mem_ordinaryInvariants_iff_weyl]
  constructor
  · intro ha w μ
    have he := action_evaluation H Δ w⁻¹ μ (cartanPolynomial H Δ x)
    rw [weylAlgebraAction_apply,ha,inv_inv,coordinate_evaluation,coordinate_evaluation] at he
    exact he.symm
  · intro hx w
    change F w (cartanPolynomial H Δ x) = cartanPolynomial H Δ x
    apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → K))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro a _
    let μ := (cartanBasis H Δ).constr K a
    have he : ev μ = a := funext (fun j => Basis.constr_basis _ _ _ _)
    change aeval a _ = aeval a _
    rw [← he,action_evaluation,coordinate_evaluation,coordinate_evaluation]
    exact hx w⁻¹ μ

def invariantCoordinates : (C₀) ≃ₐ[K] (R) := by
  let f := (cartanPolynomial H Δ).comp (C₀).val
  let f' := f.codRestrict (R) fun x => (invariant_iff H Δ x.val).mpr x.property
  apply AlgEquiv.ofBijective f'
  constructor
  · exact fun _ _ he => Subtype.ext ((cartanPolynomialEquiv H Δ).injective (congrArg Subtype.val he))
  · intro p
    obtain ⟨x,hx⟩ := (cartanPolynomialEquiv H Δ).surjective p.val
    change cartanPolynomial H Δ x = p.val at hx
    exact ⟨⟨x,(invariant_iff H Δ x).mp (hx.symm ▸ p.property)⟩,Subtype.ext hx⟩

def centerEquiv : (Z) ≃ₐ[K] (R) :=
  (twistedHarishChandraEquiv H Δ).trans (invariantCoordinates H Δ)

theorem centerEquiv_apply (z : Z) :
    (centerEquiv H Δ z).val = cartanPolynomial H Δ (twistedHarishChandraHom H Δ z) := rfl

end BGG.Center.WeylReflectionPolynomial.Chevalley
