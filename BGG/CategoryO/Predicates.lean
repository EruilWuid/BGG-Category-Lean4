import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Ordinary weight decomposition and local finiteness

The Lie algebra parameters can be instantiated with specified Lie subalgebras.
No assertion that these are a Cartan or positive nilpotent subalgebra is built in.
-/
namespace BGG

variable (k H M : Type*) [Field k] [LieRing H] [LieAlgebra k H]
  [AddCommGroup M] [Module k M] [LieRingModule H M] [LieModule k H M]

/-- The ordinary weight spaces span the module. Independence is proved below for
nilpotent `H`, so in that setting this is an internal direct sum condition. -/
def WeightSemisimple : Prop :=
  (⨆ χ : H →ₗ[k] k, LieModule.weightSpace M χ) = ⊤

/-- Every vector generates a finite dimensional Lie submodule. -/
def LocallyFinite : Prop :=
  ∀ m : M, Module.Finite k (LieSubmodule.lieSpan k H ({m} : Set M))

/-- Ordinary weight spaces are independent; generalized weight spaces are used
only in the proof, and do not occur in `WeightSemisimple`. -/
theorem weightSpaces_iSupIndep [LieRing.IsNilpotent H] :
    iSupIndep (fun χ : H →ₗ[k] k =>
      (LieModule.weightSpace M χ : Submodule k M)) := by
  rw [LieSubmodule.iSupIndep_toSubmodule]
  exact ((LieModule.iSupIndep_genWeightSpace k H M).comp DFunLike.coe_injective).mono
    (fun χ => LieModule.weightSpace_le_genWeightSpace M χ)

/-- For nilpotent `H`, the predicate gives both independence and spanning
in the lattice of underlying vector subspaces (an internal direct sum). -/
theorem weightSemisimple_iff_independent_and_spanning [LieRing.IsNilpotent H] :
    WeightSemisimple k H M ↔
      iSupIndep (fun χ : H →ₗ[k] k => (LieModule.weightSpace M χ : Submodule k M)) ∧
      (⨆ χ : H →ₗ[k] k, (LieModule.weightSpace M χ : Submodule k M)) = ⊤ := by
  rw [LieSubmodule.iSup_toSubmodule_eq_top]
  exact ⟨fun h => ⟨weightSpaces_iSupIndep k H M, h⟩, fun h => h.2⟩

variable {k H M}
variable {P : Type*} [AddCommGroup P] [Module k P]
  [LieRingModule H P] [LieModule k H P]

/-- A Lie module morphism sends ordinary weight vectors to vectors of the same weight. -/
theorem map_weightSpace_le (f : M →ₗ⁅k,H⁆ P) (χ : H →ₗ[k] k) :
    (LieModule.weightSpace M χ).map f ≤ LieModule.weightSpace P χ := by
  rintro _ ⟨m, hm, rfl⟩
  change m ∈ LieModule.weightSpace M χ at hm
  rw [LieModule.mem_weightSpace] at hm ⊢
  intro x
  change ⁅x, f m⁆ = χ x • f m
  rw [← f.map_lie, hm x, map_smul]

/-- Ordinary weight decompositions descend along surjective Lie module maps. -/
theorem WeightSemisimple.of_surjective (h : WeightSemisimple k H M)
    (f : M →ₗ⁅k,H⁆ P) (hf : Function.Surjective f) : WeightSemisimple k H P := by
  unfold WeightSemisimple at h ⊢
  apply top_unique
  intro p _
  obtain ⟨m, rfl⟩ := hf p
  have hm : m ∈ (⨆ χ : H →ₗ[k] k, LieModule.weightSpace M χ) := by rw [h]; trivial
  have hmap := LieSubmodule.mem_map_of_mem (f := f) hm
  rw [LieSubmodule.map_iSup] at hmap
  exact (iSup_le fun χ => (map_weightSpace_le f χ).trans (le_iSup (fun ψ : H →ₗ[k] k => LieModule.weightSpace P ψ) χ)) hmap

omit [LieAlgebra k H] [LieModule k H M] [LieModule k H P] in
/-- Formation of the cyclic Lie submodule commutes with a Lie module morphism. -/
theorem map_lieSpan_singleton (f : M →ₗ⁅k,H⁆ P) (m : M) :
    (LieSubmodule.lieSpan k H ({m} : Set M)).map f =
      LieSubmodule.lieSpan k H ({f m} : Set P) := by
  apply le_antisymm
  · rw [LieSubmodule.map_le_iff_le_comap, LieSubmodule.lieSpan_le]
    rintro _ rfl
    exact LieSubmodule.subset_lieSpan (Set.mem_singleton _)
  · rw [LieSubmodule.lieSpan_le]
    rintro _ rfl
    exact LieSubmodule.mem_map_of_mem (LieSubmodule.subset_lieSpan (Set.mem_singleton _))

omit [LieAlgebra k H] [LieModule k H M] [LieModule k H P] in
/-- Local finiteness descends along surjective Lie module maps. -/
theorem LocallyFinite.of_surjective (h : LocallyFinite k H M)
    (f : M →ₗ⁅k,H⁆ P) (hf : Function.Surjective f) : LocallyFinite k H P := by
  intro p
  obtain ⟨m, rfl⟩ := hf p
  rw [← map_lieSpan_singleton f m]
  have := h m
  exact Module.Finite.map
    (LieSubmodule.lieSpan k H ({m} : Set M) : Submodule k M) (f : M →ₗ[k] P)

end BGG






