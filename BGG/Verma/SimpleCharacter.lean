import BGG.CategoryO.Simple
import BGG.Weight.Character

/-! Highest coefficients and support of irreducible highest-weight characters. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

@[instance_reducible] def simpleLieRingModule : LieRingModule L (SimpleQuotient H Δ μ) :=
  lieRingModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
attribute [local instance] simpleLieRingModule
@[instance_reducible] def simpleLieModule : LieModule K L (SimpleQuotient H Δ μ) :=
  lieModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
attribute [local instance] simpleLieModule lieRingModule lieModule

theorem simple_highestWeightSpace_eq_span :
    (LieModule.weightSpace (SimpleQuotient H Δ μ) μ).toSubmodule =
      Submodule.span K {simpleGenerator H Δ μ} := by
  let f := (envelopingLinearMapToLie (maximalSubmodule H Δ μ).mkQ).restrictLie H
  have he := map_weightSpace_eq_of_surjective (weightSemisimple H Δ μ) f
    (maximalSubmodule H Δ μ).mkQ_surjective μ
  have he' := congrArg LieSubmodule.toSubmodule he
  change Submodule.map f.toLinearMap (LieModule.weightSpace (Space H Δ μ) μ).toSubmodule = _ at he'
  rw [highestWeightSpace_eq_span, Submodule.map_span, Set.image_singleton] at he'
  exact he'.symm

/-- The irreducible highest weight has character coefficient one. -/
theorem simple_character_highest : weightCharacter (M := SimpleQuotient H Δ μ) μ = 1 := by
  change finrank K (LieModule.weightSpace (SimpleQuotient H Δ μ) μ).toSubmodule = 1
  rw [simple_highestWeightSpace_eq_span, finrank_span_singleton (simpleGenerator_ne_zero H Δ μ)]

/-- Irreducible highest-weight characters vanish outside the downward root cone. -/
theorem simple_character_eq_zero_of_not_le (χ : H →ₗ[K] K)
    (hχ : ¬ WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) χ μ) :
    weightCharacter (M := SimpleQuotient H Δ μ) χ = 0 := by
  have he : (LieModule.weightSpace (SimpleQuotient H Δ μ) χ).toSubmodule = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    by_contra hn
    apply hχ
    apply weight_le_highest_of_surjective H Δ μ (maximalSubmodule H Δ μ).mkQ
      (maximalSubmodule H Δ μ).mkQ_surjective ?_ hn
    exact (LieModule.mem_weightSpace χ v).mp hv
  change finrank K (LieModule.weightSpace (SimpleQuotient H Δ μ) χ).toSubmodule = 0
  rw [he, finrank_bot]

end BGG.Verma


