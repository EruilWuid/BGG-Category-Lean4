import BGG.CategoryO.Predicates
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace BGG
open scoped TensorProduct
variable {K H M N : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]
  [AddCommGroup N] [Module K N] [LieRingModule H N] [LieModule K H N]

 theorem tmul_mem_weightSpace (χ ψ : H →ₗ[K] K) {m : M} {n : N}
    (hm : m ∈ LieModule.weightSpace M χ) (hn : n ∈ LieModule.weightSpace N ψ) :
    m ⊗ₜ[K] n ∈ LieModule.weightSpace (M ⊗[K] N) (χ+ψ) := by
  rw [LieModule.mem_weightSpace] at hm hn ⊢
  intro h
  rw [TensorProduct.LieModule.lie_tmul_right, hm h, hn h,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]
  rfl

 theorem WeightSemisimple.tensor (hM : WeightSemisimple K H M) (hN : WeightSemisimple K H N) :
    WeightSemisimple K H (M ⊗[K] N) := by
  apply LieSubmodule.iSup_toSubmodule_eq_top.mp
  let W : Submodule K (M ⊗[K] N) := ⨆ χ : H →ₗ[K] K, (LieModule.weightSpace (M ⊗[K] N) χ).toSubmodule
  have hmn (χ : H →ₗ[K] K) (m : M) (hm : m ∈ LieModule.weightSpace M χ) (n : N) :
      m ⊗ₜ[K] n ∈ W := by
    have hl : (⊤ : Submodule K N) ≤ W.comap (TensorProduct.mk K M N m) := by
      rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr hN]
      refine iSup_le fun ψ => ?_
      intro n hn
      exact (le_iSup (fun η : H →ₗ[K] K => (LieModule.weightSpace (M ⊗[K] N) η).toSubmodule) (χ+ψ))
        (tmul_mem_weightSpace χ ψ hm hn)
    exact hl (by trivial)
  have ht (m : M) (n : N) : m ⊗ₜ[K] n ∈ W := by
    have hl : (⊤ : Submodule K M) ≤ W.comap ((TensorProduct.mk K M N).flip n) := by
      rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr hM]
      exact iSup_le fun χ m hm => hmn χ m hm n
    exact hl (by trivial)
  apply top_unique
  intro t htop
  clear htop
  change t ∈ W
  induction t using TensorProduct.induction_on with
  | zero => exact W.zero_mem
  | add x y hx hy => exact W.add_mem hx hy
  | tmul m n => exact ht m n
/-- Local finiteness is preserved under the diagonal tensor action. -/
theorem LocallyFinite.tensor (hM : LocallyFinite K H M) (hN : LocallyFinite K H N) :
    LocallyFinite K H (M ⊗[K] N) := by
  intro t
  suffices ∃ Q : LieSubmodule K H (M ⊗[K] N), Module.Finite K Q ∧ t ∈ Q by
    obtain ⟨Q,hQ,ht⟩ := this
    letI := hQ
    exact Submodule.finiteDimensional_of_le (show (LieSubmodule.lieSpan K H ({t} : Set (M ⊗[K] N))).toSubmodule ≤ Q.toSubmodule from LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr ht))
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨⊥, inferInstance, by simp⟩
  | add x y hx hy =>
    obtain ⟨Q,hQ,hx⟩ := hx
    obtain ⟨P,hP,hy⟩ := hy
    letI := hQ
    letI := hP
    refine ⟨Q ⊔ P, ?_, (Q ⊔ P).add_mem ((show Q ≤ Q ⊔ P from le_sup_left) hx) ((show P ≤ Q ⊔ P from le_sup_right) hy)⟩
    change Module.Finite K ↥(Q.toSubmodule ⊔ P.toSubmodule)
    infer_instance
  | tmul m n =>
    let Q := LieSubmodule.lieSpan K H ({m} : Set M)
    let P := LieSubmodule.lieSpan K H ({n} : Set N)
    letI : Module.Finite K Q := hM m
    letI : Module.Finite K P := hN n
    let f := TensorProduct.LieModule.map Q.incl P.incl
    refine ⟨f.range, ?_, ?_⟩
    · change Module.Finite K (f : Q ⊗[K] P →ₗ[K] M ⊗[K] N).range
      infer_instance
    · refine ⟨(⟨m,LieSubmodule.subset_lieSpan (Set.mem_singleton m)⟩ : Q) ⊗ₜ[K]
        (⟨n,LieSubmodule.subset_lieSpan (Set.mem_singleton n)⟩ : P), ?_⟩
      rfl

end BGG


