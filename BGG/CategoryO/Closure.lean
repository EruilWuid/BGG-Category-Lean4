import BGG.CategoryO.Basic
import Mathlib.RingTheory.Finiteness.Prod

namespace BGG
variable {k H M P : Type*} [Field k] [LieRing H] [LieAlgebra k H]
  [AddCommGroup M] [Module k M] [LieRingModule H M] [LieModule k H M]
  [AddCommGroup P] [Module k P] [LieRingModule H P] [LieModule k H P]

omit [LieAlgebra k H] [LieModule k H M] [LieModule k H P] in
/-- Local finiteness is inherited by a Lie subrepresentation. -/
theorem LocallyFinite.of_injective (h : LocallyFinite k H P)
    (f : M →ₗ⁅k,H⁆ P) (hf : Function.Injective f) : LocallyFinite k H M := by
  intro m
  apply Module.Finite.iff_fg.mpr
  apply Submodule.fg_of_fg_map_injective (f : M →ₗ[k] P) hf

  have hm := h (f m)
  have he := congrArg LieSubmodule.toSubmodule (map_lieSpan_singleton f m)
  rw [LieSubmodule.toSubmodule_map] at he
  rw [he]
  exact Module.Finite.iff_fg.mp hm

omit [LieAlgebra k H] [LieModule k H M] in
/-- A finite dimensional representation is locally finite. -/
theorem locallyFinite_of_finite [Module.Finite k M] : LocallyFinite k H M := by
  intro m
  infer_instance

/-- Componentwise action on a binary product, kept explicit. -/
@[instance_reducible] def prodLieRingModule : LieRingModule H (M × P) where
  bracket x m := (⁅x, m.1⁆, ⁅x, m.2⁆)
  add_lie x y m := Prod.ext (add_lie x y m.1) (add_lie x y m.2)
  lie_add x m n := Prod.ext (lie_add x m.1 n.1) (lie_add x m.2 n.2)
  leibniz_lie x y m := Prod.ext (leibniz_lie x y m.1) (leibniz_lie x y m.2)

attribute [local instance] prodLieRingModule

/-- Linearity of the componentwise Lie action. -/
theorem prodLieModule : LieModule k H (M × P) where
  smul_lie t x m := Prod.ext (smul_lie t x m.1) (smul_lie t x m.2)
  lie_smul t x m := Prod.ext (lie_smul t x m.1) (lie_smul t x m.2)

attribute [local instance] prodLieModule

/-- Inclusion of the left summand as a Lie module map. -/
def lieModuleInl : M →ₗ⁅k,H⁆ M × P :=
  { LinearMap.inl k M P with
    map_lie' := by
      intro x m
      change (⁅x,m⁆, (0 : P)) = (⁅x,m⁆, ⁅x,(0 : P)⁆)
      rw [lie_zero] }

/-- Inclusion of the right summand as a Lie module map. -/
def lieModuleInr : P →ₗ⁅k,H⁆ M × P :=
  { LinearMap.inr k M P with
    map_lie' := by
      intro x p
      change ((0 : M), ⁅x,p⁆) = (⁅x,(0 : M)⁆, ⁅x,p⁆)
      rw [lie_zero] }

private theorem WeightSemisimple.map_mem (h : WeightSemisimple k H M)
    (f : M →ₗ⁅k,H⁆ P) (m : M) :
    f m ∈ ⨆ χ : H →ₗ[k] k, LieModule.weightSpace P χ := by
  have hm : m ∈ (⨆ χ : H →ₗ[k] k, LieModule.weightSpace M χ) := by rw [h]; trivial
  have hh := LieSubmodule.mem_map_of_mem (f := f) hm
  rw [LieSubmodule.map_iSup] at hh
  exact (iSup_le fun χ => (map_weightSpace_le f χ).trans
    (le_iSup (fun ψ : H →ₗ[k] k => LieModule.weightSpace P ψ) χ)) hh

/-- Ordinary weight decompositions are preserved by binary direct sums. -/
theorem WeightSemisimple.prod (hM : WeightSemisimple k H M)
    (hP : WeightSemisimple k H P) : WeightSemisimple k H (M × P) := by
  apply top_unique
  rintro ⟨m, p⟩ _
  have hl := hM.map_mem (lieModuleInl (P := P)) m
  have hr := hP.map_mem (lieModuleInr (M := M)) p
  have hh := (⨆ χ : H →ₗ[k] k, LieModule.weightSpace (M × P) χ).add_mem hl hr
  have he : lieModuleInl (k := k) (H := H) m + lieModuleInr (k := k) (H := H) p = (m,p) := by
    change (m, (0 : P)) + ((0 : M), p) = (m,p)
    simp
  rw [he] at hh
  exact hh

omit [LieAlgebra k H] [LieModule k H M] [LieModule k H P] in
/-- Local finiteness is preserved by binary direct sums. -/
theorem LocallyFinite.prod (hM : LocallyFinite k H M)
    (hP : LocallyFinite k H P) : LocallyFinite k H (M × P) := by
  rintro ⟨m,p⟩
  let S := LieSubmodule.lieSpan k H ({m} : Set M)
  let T := LieSubmodule.lieSpan k H ({p} : Set P)
  let Q : LieSubmodule k H (M × P) :=
    { S.toSubmodule.prod T.toSubmodule with
      lie_mem := fun {x v} hv => ⟨S.lie_mem hv.1, T.lie_mem hv.2⟩ }
  have hQ : Module.Finite k Q := Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp (hM m)).prod (Module.Finite.iff_fg.mp (hP p)))
  have hle : LieSubmodule.lieSpan k H ({(m,p)} : Set (M × P)) ≤ Q := by
    rw [LieSubmodule.lieSpan_le]
    rintro _ rfl
    exact ⟨LieSubmodule.subset_lieSpan (Set.mem_singleton _),
      LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  exact Submodule.finiteDimensional_of_le (show
    (LieSubmodule.lieSpan k H ({(m,p)} : Set (M × P))).toSubmodule ≤ Q.toSubmodule from hle)

end BGG



namespace BGG
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k g M P : Type*} [Field k] [LieRing g] [LieAlgebra k g]
  {H N : LieSubalgebra k g}
  [AddCommGroup M] [Module k M] [Module (UniversalEnvelopingAlgebra k g) M]
  [IsScalarTower k (UniversalEnvelopingAlgebra k g) M]
  [SMulCommClass (UniversalEnvelopingAlgebra k g) k M]
  [AddCommGroup P] [Module k P] [Module (UniversalEnvelopingAlgebra k g) P]
  [IsScalarTower k (UniversalEnvelopingAlgebra k g) P]
  [SMulCommClass (UniversalEnvelopingAlgebra k g) k P]

/-- Binary direct sums preserve all three defining conditions of category O. -/
theorem IsInCategoryO.prod (hM : IsInCategoryO k g H N M)
    (hP : IsInCategoryO k g H N P) : IsInCategoryO k g H N (M × P) := by
  let := lieRingModuleOfEnveloping (k := k) (g := g) (M := M)
  let := lieModuleOfEnveloping (k := k) (g := g) (M := M)
  let := lieRingModuleOfEnveloping (k := k) (g := g) (M := P)
  let := lieModuleOfEnveloping (k := k) (g := g) (M := P)
  obtain ⟨hMf, hMw, hMl⟩ := hM
  obtain ⟨hPf, hPw, hPl⟩ := hP
  have := hMf
  have := hPf
  exact ⟨inferInstance, hMw.prod hPw, hMl.prod hPl⟩

end BGG


