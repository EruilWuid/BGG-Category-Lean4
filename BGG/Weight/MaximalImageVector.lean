import BGG.CategoryO.HighestWeight
import BGG.Weight.FiniteBasis

/-! A highest surviving weight for a linear map out of a finite weight
module. No equivariance with the raising operators is needed. -/
set_option Elab.async false
noncomputable section
namespace BGG
open Module LieModule
open scoped Classical
variable {K H M V I : Type*} [Field K] [CharZero K] [LieRing H] [LieAlgebra K H]
  [LieRing.IsNilpotent H] [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]
  [AddCommGroup V] [Module K V] [Module.Finite K M]
set_option maxHeartbeats 1300000

theorem exists_maximal_image_weight (hM : WeightSemisimple K H M)
    (α : I → H →ₗ[K] K) (hα : LinearIndependent K α) (E : I → M →ₗ[K] M)
    (hshift : ∀ i (χ : H →ₗ[K] K) x, x ∈ weightSpace M χ → E i x ∈ weightSpace M (χ + α i))
    (f : M →ₗ[K] V) (hn : ∃ x, f x ≠ 0) :
    ∃ χ : H →ₗ[K] K, ∃ x : M, f x ≠ 0 ∧ x ∈ weightSpace M χ ∧ ∀ i, f (E i x) = 0 := by
  let := weightOrder α hα
  let T := {χ : H →ₗ[K] K | ∃ x, x ∈ weightSpace M χ ∧ f x ≠ 0}
  have ht : T.Finite := by
    apply (WellFoundedGT.finite_ne_bot_of_iSupIndep (weightSpaces_iSupIndep K H M)).subset
    rintro χ ⟨x,hx,hf⟩
    exact (weightSpace M χ).toSubmodule.ne_bot_iff.mpr ⟨x,hx,fun hz => hf (by rw [hz,map_zero])⟩
  have hne : T.Nonempty := by
    obtain ⟨v,hv⟩ := hn
    obtain ⟨b,μ,hb⟩ := hM.exists_fin_weightBasis
    by_contra hc
    have hz (i) : f (b i) = 0 := by
      by_contra he
      exact hc ⟨μ i,b i,(mem_weightSpace _ _).mpr (hb i),he⟩
    apply hv
    rw [← b.sum_repr v,map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul,hz,smul_zero]
  obtain ⟨χ,⟨x,hx,hf⟩,hmax⟩ := ht.exists_maximal hne
  refine ⟨χ,x,hf,hx,fun i => ?_⟩
  by_contra he
  have hm : χ + α i ∈ T := ⟨E i x,hshift i χ x hx,he⟩
  have hle : χ ≤ χ + α i := weightLE_add_simpleRoot α χ i
  have heq := le_antisymm (hmax hm hle) hle
  exact hα.ne_zero i (add_left_cancel (heq.trans (add_zero χ).symm))

end BGG
