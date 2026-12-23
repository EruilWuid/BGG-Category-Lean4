import BGG.CategoryO.Predicates
import BGG.Weight.Character
import Mathlib.Algebra.DirectSum.Module

/-! Finite ordinary weight bases for trace computations. -/
noncomputable section
namespace BGG
open Module
variable {K H M : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [LieRing.IsNilpotent H] [AddCommGroup M] [Module K M]
  [LieRingModule H M] [LieModule K H M]

/-- A finite-dimensional ordinary weight module has a finite basis of weight vectors. -/
theorem WeightSemisimple.exists_fin_weightBasis [Module.Finite K M]
    (hM : WeightSemisimple K H M) :
    ∃ (b : Basis (Fin (finrank K M)) K M) (χ : Fin (finrank K M) → H →ₗ[K] K),
      ∀ i h, ⁅h,b i⁆ = χ i h • b i := by
  classical
  let N : (H →ₗ[K] K) → Submodule K M := fun χ => (LieModule.weightSpace M χ).toSubmodule
  have hD : DirectSum.IsInternal N :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (weightSpaces_iSupIndep K H M) (LieSubmodule.iSup_toSubmodule_eq_top.mpr hM)
  let b := hD.collectedBasis (fun χ => Module.finBasis K (N χ))
  let e := b.indexEquiv (Module.finBasis K M)
  refine ⟨b.reindex e, (fun i => (e.symm i).1), ?_⟩
  intro i h
  have hm : b (e.symm i) ∈ N (e.symm i).1 := hD.collectedBasis_mem _ _
  simpa only [Basis.reindex_apply] using (LieModule.mem_weightSpace _ _).mp hm h

/-- Every nonzero weight space occurs among the weights of any homogeneous basis. -/
theorem exists_index_of_weight_vector {I : Type*} (b : Basis I K M)
    (χ : I → H →ₗ[K] K) (hb : ∀ i h, ⁅h,b i⁆ = χ i h • b i)
    {ψ : H →ₗ[K] K} {v : M} (hv : v ∈ LieModule.weightSpace M ψ) (hv0 : v ≠ 0) :
    ∃ i, χ i = ψ := by
  classical
  by_contra hn
  have he : {i : I | χ i = ψ} = ∅ := by
    ext i
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hi => hn ⟨i, hi⟩
  have hs : v ∈ Submodule.span K (b '' {i : I | χ i = ψ}) := by
    rw [← weightSpace_eq_span_basis b χ hb ψ]
    exact hv
  rw [he, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hs
  exact hv0 hs

end BGG

