import BGG.Examples.Sl3.ExteriorSubsets

/-! The middle column of the A₂ table in §6.4, with multiplicities
and a vanishing statement for all weights outside the displayed table. -/
set_option Elab.async false
noncomputable section
namespace BGG.Examples.Sl3
open LieAlgebra.IsKilling BGG.Lie.RootTriangular Module BGG.Lie.BorelExteriorWeights
open scoped Classical
local notation "Δ" => standardBase
local notation "Wt" => cartan →ₗ[ℂ] ℂ
local notation "I" => Fin (finrank ℂ (nNeg cartan Δ))
local notation "X" => BGG.Lie.BorelQuotient.Space cartan Δ
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false


def wedgeSupport (n : ℕ) (μ : Wt) : Prop :=
  ∃ z ∈ wedgeTable n, negativeSimpleWeight z.1 z.2 = μ

theorem wedgeWeight_injective (n : ℕ) : Function.Injective (exteriorWeight cartan Δ n) := by
  intro s t he
  rw [wedgeWeight_coordinates,wedgeWeight_coordinates,negativeSimpleWeight_eq_iff] at he
  have hs := wedgePair_unique (wedgeSubset s) (wedgeSubset t)
    ((wedgeSubset_card s).trans (wedgeSubset_card t).symm) (Prod.ext he.1 he.2)
  exact Subtype.ext ((wedgeSubset_recover s).symm.trans
    ((congrArg (Finset.map negativeLetterIndex.toEmbedding) hs).trans (wedgeSubset_recover t)))

theorem wedgeSupport_iff (n : ℕ) (μ : Wt) :
    wedgeSupport n μ ↔ ∃ s : Set.powersetCard (I) n, exteriorWeight cartan Δ n s = μ := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨s,hs,hp⟩ := wedgePair_onto n z hz
    obtain ⟨t,ht⟩ := wedgeSubset_onto n s hs
    exact ⟨t,by rw [wedgeWeight_coordinates,ht,hp]⟩
  · rintro ⟨s,rfl⟩
    exact ⟨wedgePair (wedgeSubset s),by simpa only [wedgeSubset_card] using wedgePair_mem (wedgeSubset s),(wedgeWeight_coordinates s).symm⟩

theorem exterior_weight_table (n : ℕ) (μ : Wt) :
    finrank ℂ (LieModule.weightSpace (⋀[ℂ]^n (X)) μ) = if wedgeSupport n μ then 1 else 0 := by
  rw [finrank_weightSpace]
  let S := {s : Set.powersetCard (I) n // (exteriorWeight cartan Δ n s : cartan → ℂ) = μ}
  have he (s : S) : exteriorWeight cartan Δ n s.val = μ := LinearMap.ext (congrFun s.property)
  by_cases hs : wedgeSupport n μ
  · rw [ite_eq_left hs]
    obtain ⟨s,h⟩ := (wedgeSupport_iff n μ).mp hs
    let x : S := ⟨s,by rw [h]⟩
    apply Fintype.card_eq_one_iff.mpr
    exact ⟨x,fun y => Subtype.ext (wedgeWeight_injective n ((he y).trans (he x).symm))⟩
  · let : IsEmpty S := ⟨fun s => hs ((wedgeSupport_iff n μ).mpr ⟨s.val,he s⟩)⟩
    rw [ite_eq_right hs]
    exact Fintype.card_eq_zero (α := S)

theorem exterior_coordinate_table (n p q : ℕ) :
    finrank ℂ (LieModule.weightSpace (⋀[ℂ]^n (X)) (negativeSimpleWeight p q)) =
      if (p,q) ∈ wedgeTable n then 1 else 0 := by
  rw [exterior_weight_table]
  have he : wedgeSupport n (negativeSimpleWeight p q) ↔ (p,q) ∈ wedgeTable n := by
    constructor
    · rintro ⟨⟨i,j⟩,h,hij⟩
      obtain ⟨rfl,rfl⟩ := (negativeSimpleWeight_eq_iff i j p q).mp hij
      exact h
    · exact fun h => ⟨(p,q),h,rfl⟩
  simp only [he]

end BGG.Examples.Sl3
