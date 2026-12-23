import BGG.CategoryO.Closure
import Mathlib.Algebra.Lie.Quotient
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Weight decompositions of submodules

For a nilpotent acting Lie algebra, weight independence in the quotient shows
that every component of a vector in an invariant subspace stays in that subspace.
The ambient representation need not be finite dimensional.
-/

namespace BGG

variable {k H M : Type*} [Field k] [LieRing H] [LieAlgebra k H]
  [LieRing.IsNilpotent H] [AddCommGroup M] [Module k M]
  [LieRingModule H M] [LieModule k H M]

/-- Every summand of a finite sum of distinct ordinary weights belongs to a Lie
submodule whenever their sum does. -/
theorem weight_component_mem (N : LieSubmodule k H M)
    (s : Finset (H →ₗ[k] k)) (v : (H →ₗ[k] k) → M)
    (hv : ∀ χ ∈ s, v χ ∈ LieModule.weightSpace M χ)
    (hs : ∑ χ ∈ s, v χ ∈ N) :
    ∀ χ ∈ s, v χ ∈ N := by
  let q := LieSubmodule.Quotient.mk' N
  have hq : ∀ χ ∈ s, q (v χ) ∈ LieModule.weightSpace (M ⧸ N) χ := by
    intro χ hχ
    exact map_weightSpace_le q χ (LieSubmodule.mem_map_of_mem (hv χ hχ))
  have hz : ∑ χ ∈ s, q (v χ) = 0 := by
    rw [← map_sum]
    exact (LieSubmodule.Quotient.mk_eq_zero N).mpr hs
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero
    (fun χ : H →ₗ[k] k => (LieModule.weightSpace (M ⧸ N) χ : Submodule k (M ⧸ N)))).mp
      (weightSpaces_iSupIndep k H (M ⧸ N)) s (fun χ => q (v χ)) hq hz
  intro χ hχ
  exact (LieSubmodule.Quotient.mk_eq_zero N).mp (hzero χ hχ)

/-- Ordinary weight decompositions are inherited by Lie submodules. -/
theorem WeightSemisimple.submodule (h : WeightSemisimple k H M)
    (N : LieSubmodule k H M) : WeightSemisimple k H N := by
  classical
  apply top_unique
  intro m _
  have hm : (m : M) ∈ ⨆ χ : H →ₗ[k] k,
      (LieModule.weightSpace M χ : Submodule k M) := by
    rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr h]
    trivial
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hm
  have hsum' : ∑ χ ∈ f.support, f χ = (m : M) := hsum
  have hN : ∀ χ, f χ ∈ N := by
    intro χ
    by_cases hχ : χ ∈ f.support
    · exact weight_component_mem N f.support f (fun ψ _ => hf ψ)
        (by rw [hsum']; exact m.property) χ hχ
    · rw [Finsupp.notMem_support_iff.mp hχ]
      exact N.zero_mem
  let v : (H →ₗ[k] k) → N := fun χ => ⟨f χ, hN χ⟩
  have hv : ∀ χ : H →ₗ[k] k, v χ ∈ LieModule.weightSpace N χ := by
    intro χ
    rw [LieModule.mem_weightSpace]
    intro x
    apply Subtype.ext
    exact (LieModule.mem_weightSpace χ (f χ)).mp (hf χ) x
  have heq : ∑ χ ∈ f.support, v χ = m := by
    apply Subtype.ext
    change N.incl (∑ χ ∈ f.support, v χ) = (m : M)
    rw [map_sum]
    exact hsum'
  rw [← heq]
  exact (⨆ χ : H →ₗ[k] k, LieModule.weightSpace N χ).sum_mem
    (fun χ _ => (le_iSup (fun ψ : H →ₗ[k] k => LieModule.weightSpace N ψ) χ) (hv χ))


variable {P : Type*} [AddCommGroup P] [Module k P]
  [LieRingModule H P] [LieModule k H P]

/-- Ordinary weight decompositions are inherited along injective Lie module maps. -/
theorem WeightSemisimple.of_injective (h : WeightSemisimple k H P)
    (f : M →ₗ⁅k,H⁆ P) (hf : Function.Injective f) : WeightSemisimple k H M := by
  let e : M ≃ₗ⁅k,H⁆ f.range :=
    { LinearEquiv.ofInjective (f : M →ₗ[k] P) hf with
      map_lie' := fun {x m} => Subtype.ext (f.map_lie x m) }
  exact (h.submodule f.range).of_surjective e.symm.toLieModuleHom e.symm.surjective
end BGG


