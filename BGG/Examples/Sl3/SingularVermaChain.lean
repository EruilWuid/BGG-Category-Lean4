import BGG.Examples.Sl3.PrincipalCharacters

/-! A character calculation for either three-weight singular chain in type A₂. -/

noncomputable section

namespace BGG.Examples.Sl3

open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance] BGG.Verma.lieRingModule BGG.Verma.lieModule

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

local notation "Wt" => (cartan →ₗ[ℂ] ℂ)

/-- Each of the three Vermas contributes exactly the simple labels at or below its
own label when the endpoint, middle embedding, and negative coordinates have the indicated form. -/
theorem singular_chain_table (μ : Fin 3 → Wt) (position : Fin 3 → ℕ × ℕ)
    (hshift : ∀ i, μ i = μ 2 + negativeSimpleWeight (position i).1 (position i).2)
    (hcoord : ∀ i j : Fin 3, i < j →
      ¬ ((position i).1 ≤ (position j).1 ∧ (position i).2 ≤ (position j).2))
    (hmid : min (position 1).1 (position 1).2 = 0)
    (hlow : ∀ i, BGG.characterMultiplicity cartan standardBase
      (BGG.Verma.isInCategoryO cartan standardBase (μ i)) (μ 0) = 1)
    (hemb : BGG.Verma.Embeds cartan standardBase (μ 1) (μ 2)) (i j : Fin 3) :
    BGG.characterMultiplicity cartan standardBase (BGG.Verma.isInCategoryO cartan standardBase (μ i))
      (μ j) = if j ≤ i then 1 else 0 := by
  have hpos := BGG.Verma.characterMultiplicity_pos_of_embeds cartan standardBase hemb
  have hmidWeight : BGG.weightCharacter (M := BGG.Verma.Space cartan standardBase (μ 2)) (μ 1) = 1 := by
    conv_lhs => rw [hshift 1]
    rw [verma_weightCharacter_A2]
    simp [hmid]
  have hmidBound := BGG.characterMultiplicity_le_weight_character cartan standardBase
    (BGG.Verma.isInCategoryO cartan standardBase (μ 2)) (μ 1)
  change _ ≤ (BGG.weightCharacter (M := BGG.Verma.Space cartan standardBase (μ 2)) (μ 1) : ℤ) at hmidBound
  rw [hmidWeight] at hmidBound
  have hmid' : BGG.characterMultiplicity cartan standardBase
      (BGG.Verma.isInCategoryO cartan standardBase (μ 2)) (μ 1) = 1 := by omega
  have hweight : BGG.weightCharacter (M := BGG.Verma.Space cartan standardBase (μ i)) (μ j) =
      if (position i).1 ≤ (position j).1 ∧ (position i).2 ≤ (position j).2 then
        min ((position j).1-(position i).1) ((position j).2-(position i).2)+1 else 0 := by
    conv_lhs => rw [hshift i,hshift j]
    exact verma_weightCharacter_A2_shift (μ 2) _ _ _ _
  have hbound := BGG.characterMultiplicity_le_weight_character cartan standardBase
    (BGG.Verma.isInCategoryO cartan standardBase (μ i)) (μ j)
  change _ ≤ (BGG.weightCharacter (M := BGG.Verma.Space cartan standardBase (μ i)) (μ j) : ℤ) at hbound
  rw [hweight] at hbound
  have hn := BGG.characterMultiplicity_nonneg cartan standardBase
    (BGG.Verma.isInCategoryO cartan standardBase (μ i)) (μ j)
  by_cases hlt : i < j
  · rw [if_neg (not_le_of_gt hlt)]
    rw [if_neg (hcoord i j hlt)] at hbound
    exact le_antisymm hbound hn
  rw [if_pos (le_of_not_gt hlt)]
  fin_cases i <;> fin_cases j
  all_goals norm_num [Fin.lt_def] at hlt
  all_goals first
    | exact hlow _
    | exact BGG.Verma.characterMultiplicity_highest cartan standardBase _
    | exact hmid'

end BGG.Examples.Sl3