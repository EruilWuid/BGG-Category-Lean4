import BGG.Center.CartanInvariantCoordinates
import BGG.Weight.WeylPolynomialGenerators

/-! The polynomial presentation of the center, with the actual homogeneous
degrees measured on the twisted Harish-Chandra image. -/
noncomputable section

namespace BGG.Center.WeylReflectionPolynomial.Chevalley

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "R" => ordinaryInvariants H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "D" => weylDividedDifference H Δ
local notation "S" => homogeneousSchubertPolynomial H Δ
local notation "len" => weylLength H Δ

attribute [local instance] finiteWeyl fintypeWeyl
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

open GradedPolynomialExtension
local notation "r" => Fintype.card Δ.support

local notation "Z" => Subalgebra.center K (UniversalEnvelopingAlgebra K L)
local notation "d" => generatorDegree H Δ

def centerPolynomial : MvPolynomial (Fin (r)) K ≃ₐ[K] (Z) :=
  (polynomialIsomorphism H Δ).trans (centerEquiv H Δ).symm

theorem image_generator (j : Fin (r)) :
    cartanPolynomial H Δ (twistedHarishChandraHom H Δ (centerPolynomial H Δ (X j))) =
      generator H Δ j := by
  rw [← centerEquiv_apply,centerPolynomial,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply,generator_eq]

theorem center_degrees :
    (∀ j, (cartanPolynomial H Δ (twistedHarishChandraHom H Δ (centerPolynomial H Δ (X j)))).totalDegree =
      d j) ∧ (∏ j, d j) = Nat.card (W) ∧ (∀ j, 2 ≤ d j) ∧
        (Nonempty Δ.support → ∃ j, d j = 2) := by
  refine ⟨fun j => ?_,degrees_product H Δ,degrees_lower_bound H Δ,
    fun ⟨i⟩ => degrees_minimum H Δ i⟩
  rw [image_generator]
  exact (generator_homogeneous H Δ j).totalDegree ((independent H Δ).ne_zero j)

theorem invariant_generators :
    ∃ (a : Fin (r) → A) (n : Fin (r) → ℕ),
      AlgebraicIndependent K a ∧ Algebra.adjoin K (Set.range a) = ordinaryInvariants H Δ ∧
      (∀ j, (a j).IsHomogeneous (n j)) ∧
      (∏ j, n j) = Nat.card (W) ∧ (∀ j, 2 ≤ n j) ∧
      (Nonempty Δ.support → ∃ j, n j = 2) :=
  ⟨generator H Δ,d,independent H Δ,generates H Δ,generator_homogeneous H Δ,
    degrees_product H Δ,degrees_lower_bound H Δ,fun ⟨i⟩ => degrees_minimum H Δ i⟩

end BGG.Center.WeylReflectionPolynomial.Chevalley
