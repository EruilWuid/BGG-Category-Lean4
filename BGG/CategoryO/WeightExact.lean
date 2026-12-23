import BGG.CategoryO.Predicates
import Mathlib.Algebra.Lie.Weights.Basic

/-! Exactness of ordinary weight spaces on weight-semisimple Lie modules. -/
namespace BGG
variable {K H M P : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [LieRing.IsNilpotent H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]
  [AddCommGroup P] [Module K P] [LieRingModule H P] [LieModule K H P]

/-- A surjective map from an ordinary weight module is surjective on every weight space. -/
theorem exists_weight_preimage (hM : WeightSemisimple K H M)
    (f : M →ₗ⁅K,H⁆ P) (hf : Function.Surjective f) (μ : H →ₗ[K] K)
    {y : P} (hy : y ∈ LieModule.weightSpace P μ) :
    ∃ x ∈ LieModule.weightSpace M μ, f x = y := by
  classical
  obtain ⟨x, hx⟩ := hf y
  have hxs : x ∈ ⨆ χ : H →ₗ[K] K, (LieModule.weightSpace M χ : Submodule K M) := by
    rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr hM]
    trivial
  obtain ⟨a, ha, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hxs
  have hsum₀ : ∑ χ ∈ a.support, a χ = x := hsum
  have hsum' : ∑ χ ∈ a.support, f (a χ) = y := by
    rw [← map_sum, hsum₀, hx]
  have hfa (χ : H →ₗ[K] K) : f (a χ) ∈ LieModule.weightSpace P χ :=
    map_weightSpace_le f χ (LieSubmodule.mem_map_of_mem (ha χ))
  have hd := (iSupIndep_def.mp (weightSpaces_iSupIndep K H P)) μ
  by_cases hm : μ ∈ a.support
  · refine ⟨a μ, ha μ, ?_⟩
    have he : y - f (a μ) = ∑ χ ∈ a.support.erase μ, f (a χ) := by
      have hh := Finset.sum_erase_add a.support (fun χ => f (a χ)) hm
      rw [hsum'] at hh
      exact sub_eq_iff_eq_add.mpr hh.symm
    have hyw : y - f (a μ) ∈ (LieModule.weightSpace P μ : Submodule K P) :=
      sub_mem hy (hfa μ)
    have hyo : y - f (a μ) ∈ ⨆ χ : H →ₗ[K] K, ⨆ (_ : χ ≠ μ),
        (LieModule.weightSpace P χ : Submodule K P) := by
      rw [he]
      apply Submodule.sum_mem
      intro χ hχ
      exact Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem
        (Finset.mem_erase.mp hχ).1 (hfa χ))
    exact (sub_eq_zero.mp (Submodule.disjoint_def.mp hd _ hyw hyo)).symm
  · have hyo : y ∈ ⨆ χ : H →ₗ[K] K, ⨆ (_ : χ ≠ μ),
        (LieModule.weightSpace P χ : Submodule K P) := by
      rw [← hsum']
      apply Submodule.sum_mem
      intro χ hχ
      have hne : χ ≠ μ := by rintro rfl; exact hm hχ
      exact Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hne (hfa χ))
    have hz : y = 0 := Submodule.disjoint_def.mp hd _ hy hyo
    exact ⟨0, (LieModule.weightSpace M μ).zero_mem, by simp [hz]⟩

/-- Formation of an ordinary weight space commutes with surjective maps from weight modules. -/
theorem map_weightSpace_eq_of_surjective (hM : WeightSemisimple K H M)
    (f : M →ₗ⁅K,H⁆ P) (hf : Function.Surjective f) (μ : H →ₗ[K] K) :
    (LieModule.weightSpace M μ).map f = LieModule.weightSpace P μ := by
  apply le_antisymm (map_weightSpace_le f μ)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := exists_weight_preimage hM f hf μ hy
  exact LieSubmodule.mem_map_of_mem hx

/-- The restricted map between ordinary weight spaces. -/
def weightSpaceMap (f : M →ₗ⁅K,H⁆ P) (μ : H →ₗ[K] K) :
    LieModule.weightSpace M μ →ₗ[K] LieModule.weightSpace P μ :=
  { toFun := fun x => ⟨f x, map_weightSpace_le f μ (LieSubmodule.mem_map_of_mem x.property)⟩
    map_add' := fun x y => Subtype.ext (map_add f (x : M) (y : M))
    map_smul' := fun r x => Subtype.ext (map_smul f r (x : M)) }

theorem weightSpaceMap_surjective (hM : WeightSemisimple K H M)
    (f : M →ₗ⁅K,H⁆ P) (hf : Function.Surjective f) (μ : H →ₗ[K] K) :
    Function.Surjective (weightSpaceMap f μ) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, hxy⟩ := exists_weight_preimage hM f hf μ hy
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

end BGG

