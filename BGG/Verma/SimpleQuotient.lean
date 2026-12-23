import BGG.CategoryO.WeightSubmodule
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Unique simple quotients of cyclic weight modules

A cyclic weight module whose generator spans its own weight space has a unique
maximal proper submodule. The proof uses ordinary weight decomposition and does
not use Noetherianity or finite dimensionality of the ambient module.
-/

namespace BGG
namespace CyclicWeight

variable {k A H M : Type*} [Field k] [Ring A] [Algebra k A]
  [LieRing H] [LieAlgebra k H] [LieRing.IsNilpotent H]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [LieRingModule H M] [LieModule k H M]

/-- The sum of all weight spaces other than a fixed weight. -/
def otherWeights (μ : H →ₗ[k] k) : Submodule k M :=
  ⨆ χ : H →ₗ[k] k, ⨆ (_ : χ ≠ μ), (LieModule.weightSpace M χ : Submodule k M)

variable {v : M} (hcyclic : Submodule.span A {v} = ⊤)
  (μ : H →ₗ[k] k)
  (hweight : (LieModule.weightSpace M μ : Submodule k M) = Submodule.span k {v})

include hcyclic hweight in
/-- A proper submodule cannot meet the cyclic generator's one-dimensional weight space. -/
theorem proper_weight_eq_zero (Q : Submodule A M) (hQ : Q ≠ ⊤)
    {m : M} (hm : m ∈ Q) (hmw : m ∈ LieModule.weightSpace M μ) : m = 0 := by
  have hmspan : m ∈ Submodule.span k {v} := hweight ▸ hmw
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hmspan
  by_cases ha : a = 0
  · simp [ha]
  · have hv : v ∈ Q := by
      have hh := (Q.restrictScalars k).smul_mem a⁻¹ hm
      change v ∈ Q.restrictScalars k
      simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using hh
    have htop : Q = ⊤ := by
      apply top_unique
      rw [← hcyclic]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
    exact (hQ htop).elim

variable (hstable : ∀ (Q : Submodule A M) (x : H) (m : M), m ∈ Q → ⁅x,m⁆ ∈ Q)
  (hsemisimple : WeightSemisimple k H M)

include hcyclic hweight hstable hsemisimple in
/-- Every proper submodule is contained in the sum of the other weight spaces. -/
theorem proper_le_otherWeights (Q : Submodule A M) (hQ : Q ≠ ⊤) :
    Q.restrictScalars k ≤ otherWeights (M := M) μ := by
  classical
  intro m hm
  let QH : LieSubmodule k H M :=
    { Q.restrictScalars k with lie_mem := fun {x m} hm => hstable Q x m hm }
  have hw : m ∈ ⨆ χ : H →ₗ[k] k,
      (LieModule.weightSpace M χ : Submodule k M) := by
    rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr hsemisimple]
    trivial
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hw
  have hsum' : ∑ χ ∈ f.support, f χ = m := hsum
  have hcomponents : ∀ χ ∈ f.support, f χ ∈ QH :=
    weight_component_mem QH f.support f (fun χ _ => hf χ) (by rw [hsum']; exact hm)
  rw [← hsum']
  apply Submodule.sum_mem
  intro χ hχ
  by_cases he : χ = μ
  · subst χ
    rw [proper_weight_eq_zero hcyclic μ hweight Q hQ (hcomponents μ hχ) (hf μ)]
    exact Submodule.zero_mem _
  · exact Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem he (hf χ))

/-- The sum of all proper submodules, before proving that the sum itself is proper. -/
def maximalCandidate : Submodule A M := sSup {Q : Submodule A M | Q ≠ ⊤}

include hcyclic hweight hstable hsemisimple in
theorem maximalCandidate_le_otherWeights :
    (maximalCandidate (A := A) (M := M)).restrictScalars k ≤ otherWeights (M := M) μ := by
  rw [maximalCandidate, Submodule.restrictScalars_sSup]
  apply sSup_le
  rintro _ ⟨Q, hQ, rfl⟩
  exact proper_le_otherWeights hcyclic μ hweight hstable hsemisimple Q hQ

include hweight in
theorem generator_notMem_otherWeights (hv : v ≠ 0) :
    v ∉ otherWeights (M := M) μ := by
  intro hvother
  have hvweight : v ∈ (LieModule.weightSpace M μ : Submodule k M) := by
    rw [hweight]
    exact Submodule.mem_span_singleton_self v
  have hd := (iSupIndep_def.mp (weightSpaces_iSupIndep k H M)) μ
  have hz := (Submodule.disjoint_def.mp hd) v hvweight hvother
  exact hv hz

include hcyclic hweight hstable hsemisimple in
/-- The sum of all proper submodules is itself proper. -/
theorem maximalCandidate_ne_top (hv : v ≠ 0) :
    maximalCandidate (A := A) (M := M) ≠ ⊤ := by
  intro he
  have hvmax : v ∈ maximalCandidate (A := A) (M := M) := by rw [he]; trivial
  exact generator_notMem_otherWeights μ hweight hv
    (maximalCandidate_le_otherWeights hcyclic μ hweight hstable hsemisimple hvmax)

include hcyclic hweight hstable hsemisimple in
/-- The canonical maximal submodule is maximal among proper submodules. -/
theorem maximalCandidate_isCoatom (hv : v ≠ 0) :
    IsCoatom (maximalCandidate (A := A) (M := M)) := by
  rw [isCoatom_iff_ge_of_le]
  refine ⟨maximalCandidate_ne_top hcyclic μ hweight hstable hsemisimple hv, ?_⟩
  intro Q hQ _
  exact le_sSup hQ

include hcyclic hweight hstable hsemisimple in
/-- A cyclic ordinary weight module with a one-dimensional generator weight has
exactly one maximal proper submodule. -/
theorem existsUnique_maximal (hv : v ≠ 0) :
    ∃! Q : Submodule A M, IsCoatom Q := by
  refine ⟨maximalCandidate, maximalCandidate_isCoatom hcyclic μ hweight hstable hsemisimple hv, ?_⟩
  intro Q hQ
  exact (hQ.le_iff_eq
    (maximalCandidate_ne_top hcyclic μ hweight hstable hsemisimple hv)).mp (le_sSup hQ.ne_top) |>.symm

include hcyclic hweight hstable hsemisimple in
/-- Quotienting by the canonical maximal submodule gives a nonzero simple module. -/
theorem simple_quotient (hv : v ≠ 0) :
    IsSimpleModule A (M ⧸ maximalCandidate (A := A) (M := M)) :=
  isSimpleModule_iff_isCoatom.mpr
    (maximalCandidate_isCoatom hcyclic μ hweight hstable hsemisimple hv)

end CyclicWeight
end BGG

