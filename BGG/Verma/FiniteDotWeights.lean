import BGG.Verma.ExtremalWeights
import BGG.Center.DominantShift

/-! Ordinary weights of a finite simple module meet its shifted Weyl orbit only at the highest weight. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance] simpleLieRingModule simpleLieModule
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- If the inverse ordinary translate of a dot translate lies below the original weight, the dot translate is unchanged. -/
theorem dot_weight_eq_of_inverse_le (ν : H →ₗ[K] K) (w : (rootSystem H).weylGroup)
    (hle : WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i)
      (w⁻¹ • Center.dotAction H Δ w.val ν) ν) : Center.dotAction H Δ w.val ν = ν := by
  let g : Center.simpleReflectionGroup H Δ := ⟨w⁻¹.val, by
    rw [Center.simpleReflectionGroup_eq_weylGroup]
    exact w⁻¹.property⟩
  let μ := Center.dotAction H Δ w.val ν
  have ht : g • μ = ν + Center.rho H Δ - g • Center.rho H Δ := by
    change w⁻¹ • (w • (ν + Center.rho H Δ) - Center.rho H Δ) = _
    rw [smul_sub, inv_smul_smul]
    rfl
  have hr := Center.dominantIntegral_weylBounded H Δ _ (Center.rho_dominantIntegral H Δ) g
  have hlo : WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) ν (g • μ) := by
    obtain ⟨c,hc⟩ := hr
    refine ⟨c,?_⟩
    rw [ht]
    convert hc using 1 <;> abel
  have he : g • μ = ν := weightLE_antisymm Δ.linearIndepOn_root hle hlo
  have hgr : g • Center.rho H Δ = Center.rho H Δ := by
    rw [ht] at he
    exact (add_left_cancel (sub_eq_iff_eq_add.mp he)).symm
  have hfix := Center.weyl_fixes_all_of_fixes_rho H Δ g hgr μ
  exact hfix.symm.trans he

/-- A finite simple highest-weight module has no ordinary weight at another point of its dot orbit. -/
theorem simple_character_dot_eq_zero (ν : H →ₗ[K] K) (hν : DominantIntegral H Δ ν)
    (w : (rootSystem H).weylGroup) (hne : Center.dotAction H Δ w.val ν ≠ ν) :
    BGG.weightCharacter (M:=SimpleQuotient H Δ ν) (Center.dotAction H Δ w.val ν) = 0 := by
  letI := simpleQuotient_finite_of_dominantIntegral H Δ ν hν
  rw [← WeightReflection.weightCharacter_weyl H w⁻¹ (Center.dotAction H Δ w.val ν)]
  exact simple_character_eq_zero_of_not_le H Δ ν _
    (fun hle => hne (dot_weight_eq_of_inverse_le H Δ ν w hle))

/-- The complete ordinary-weight character on the highest weight's dot orbit is a single diagonal coefficient. -/
theorem simple_character_dot (ν : H →ₗ[K] K) (hν : DominantIntegral H Δ ν)
    (w : (rootSystem H).weylGroup) :
    BGG.weightCharacter (M:=SimpleQuotient H Δ ν) (Center.dotAction H Δ w.val ν) =
      if Center.dotAction H Δ w.val ν = ν then 1 else 0 := by
  classical
  by_cases he : Center.dotAction H Δ w.val ν = ν
  · rw [if_pos he, he]
    exact simple_character_highest H Δ ν
  · rw [if_neg he]
    exact simple_character_dot_eq_zero H Δ ν hν w he

end BGG.Verma
