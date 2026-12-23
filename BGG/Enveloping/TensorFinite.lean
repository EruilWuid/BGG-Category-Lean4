import BGG.Enveloping.TensorAction
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Basic

noncomputable section
namespace BGG
open Module
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

-- A finite-dimensional tensor factor preserves finite generation for the diagonal action.
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction in
theorem tensorEnvelopingModule_finite [Module.Finite K M]
    [Module.Finite (UniversalEnvelopingAlgebra K L) N] :
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=M) (N:=N)
    Module.Finite (UniversalEnvelopingAlgebra K L) (M ⊗[K] N) := by
  classical
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=M) (N:=N)
  letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=M) (N:=N)
  letI := tensorEnvelopingModule_smulCommClass (K:=K) (L:=L) (M:=M) (N:=N)
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R:=UniversalEnvelopingAlgebra K L) (M:=N)
  let b := Module.finBasis K M
  let Q := Submodule.span (UniversalEnvelopingAlgebra K L)
    (Set.range (fun p : Fin (finrank K M) × s => b p.1 ⊗ₜ[K] (p.2 : N)))
  have hQfg : Q.FG := Submodule.fg_span (Set.finite_range _)
  let S : Submodule K N := {
    carrier := {n | ∀ m : M, m ⊗ₜ[K] n ∈ Q}
    zero_mem' := by intro m; simp
    add_mem' := by intro n p hn hp m; simpa only [TensorProduct.tmul_add] using Q.add_mem (hn m) (hp m)
    smul_mem' := by
      intro r n hn m
      rw [TensorProduct.tmul_smul]
      exact (Q.restrictScalars K).smul_mem r (hn m) }
  have hS (x : L) (n : N) (hn : n ∈ S) : UniversalEnvelopingAlgebra.ι K x • n ∈ S := by
    intro m
    have hleft := Q.smul_mem (UniversalEnvelopingAlgebra.ι K x) (hn m)
    rw [tensorEnvelopingModule_iota_tmul] at hleft
    exact (Q.add_mem_iff_right (hn (UniversalEnvelopingAlgebra.ι K x • m))).mp hleft
  let T : Submodule (UniversalEnvelopingAlgebra K L) N :=
    { S.toAddSubmonoid with smul_mem' := fun a n hn => enveloping_smul_mem S hS a n hn }
  have hsT : (s : Set N) ⊆ T := by
    intro n hn
    intro m
    rw [← b.sum_repr m, TensorProduct.sum_tmul]
    apply Q.sum_mem
    intro i hi
    rw [← TensorProduct.smul_tmul']
    apply (Q.restrictScalars K).smul_mem
    exact Submodule.subset_span (Set.mem_range.mpr ⟨(i,⟨n,hn⟩),rfl⟩)
  have hT : T = ⊤ := top_unique (hs ▸ Submodule.span_le.mpr hsT)
  have hQ : Q = ⊤ := by
    apply top_unique
    intro t ht
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => exact Q.zero_mem
    | add x y hx hy => exact Q.add_mem hx hy
    | tmul m n =>
      have hn : n ∈ T := by rw [hT]; trivial
      exact hn m
  exact Module.finite_def.mpr (hQ ▸ hQfg)
end BGG




