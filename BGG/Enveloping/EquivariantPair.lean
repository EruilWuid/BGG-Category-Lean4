import BGG.Enveloping.TensorEquiv
import BGG.Enveloping.TensorFinite

/-! Bilinear equivariant maps of enveloping modules and nonvanishing
on a cyclic generator of the second argument. -/
set_option Elab.async false
noncomputable section
namespace BGG.EquivariantPair
open Module
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ι" => UniversalEnvelopingAlgebra.ι K
variable
  {F : Type*} [AddCommGroup F] [Module K F] [Module (UniversalEnvelopingAlgebra K L) F]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) F] [SMulCommClass (UniversalEnvelopingAlgebra K L) K F]
  {E : Type*} [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E] [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
  {D : Type*} [AddCommGroup D] [Module K D] [Module (UniversalEnvelopingAlgebra K L) D]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) D] [SMulCommClass (UniversalEnvelopingAlgebra K L) K D]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000


structure Pair (K L F E D : Type*) [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup F] [Module K F] [Module (UniversalEnvelopingAlgebra K L) F]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) F] [SMulCommClass (UniversalEnvelopingAlgebra K L) K F]
  [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E] [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
  [AddCommGroup D] [Module K D] [Module (UniversalEnvelopingAlgebra K L) D]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) D] [SMulCommClass (UniversalEnvelopingAlgebra K L) K D] where
  apply : F →ₗ[K] E →ₗ[K] D
  lie : ∀ (x : L) (y : F) (v : E), UniversalEnvelopingAlgebra.ι K x • apply y v =
    apply (UniversalEnvelopingAlgebra.ι K x • y) v + apply y (UniversalEnvelopingAlgebra.ι K x • v)

attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction

def ofTensor :
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=F) (N:=E)
    (F ⊗[K] E →ₗ[U] D) → Pair K L F E D := by
  let := tensorEnvelopingModule (K:=K) (L:=L) (M:=F) (N:=E)
  let := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=F) (N:=E)
  intro a
  refine ⟨TensorProduct.curry (a.restrictScalars K),?_⟩
  intro x y v
  change ι x • a (y ⊗ₜ[K] v) = a ((ι x • y) ⊗ₜ[K] v) + a (y ⊗ₜ[K] (ι x • v))
  rw [← map_smul,tensorEnvelopingModule_iota_tmul,map_add]

theorem on_cyclic (a : Pair K L F E D) (hn : ∃ y v, a.apply y v ≠ 0)
    (v : E) (hv : Submodule.span U ({v} : Set E) = ⊤) :
    ∃ y, a.apply y v ≠ 0 := by
  by_contra! h
  let S : Submodule K E := ⨅ y : F, (a.apply y).ker
  have mem (u : E) : u ∈ S ↔ ∀ y, a.apply y u = 0 := by
    simp only [S,Submodule.mem_iInf,LinearMap.mem_ker]
  have hs (x : L) (t : E) (ht : t ∈ S) : ι x • t ∈ S := by
    apply (mem _).mpr
    intro y
    have he := a.lie x y t
    rw [(mem _).mp ht y,(mem _).mp ht (ι x • y),smul_zero,zero_add] at he
    exact he.symm
  let T : Submodule U E :=
    { S.toAddSubmonoid with smul_mem' := fun r u hu => enveloping_smul_mem S hs r u hu }
  have ht : T = ⊤ := top_unique (hv ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((mem _).mpr h)))
  obtain ⟨y,u,hu⟩ := hn
  exact hu ((mem u).mp (show u ∈ T by rw [ht];trivial) y)

theorem tensor_nonzero :
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=F) (N:=E)
    ∀ a : F ⊗[K] E →ₗ[U] D, a ≠ 0 → ∃ y v, (ofTensor a).apply y v ≠ 0 := by
  let := tensorEnvelopingModule (K:=K) (L:=L) (M:=F) (N:=E)
  intro a ha
  by_contra! h
  apply ha
  apply LinearMap.ext
  intro t
  change a t = 0
  induction t using TensorProduct.inductionOn with
  | tmul y v => exact h y v
  | add _ _ ht hu => rw [map_add,ht,hu,add_zero]

end BGG.EquivariantPair
