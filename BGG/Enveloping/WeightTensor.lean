import BGG.Enveloping.HomogeneousMaps
import BGG.Enveloping.TensorEquiv
import BGG.Weight.Tensor

/-! Common Lie-generator weight shifts are preserved by the diagonal tensor action. -/

noncomputable section

namespace BGG.EnvelopingWeightTensor

open BGG.WeightHomogeneous
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction

variable {K H M N : Type*} [Field K] [LieRing H] [LieAlgebra K H] [LieRing.IsNilpotent H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]
  [AddCommGroup N] [Module K N] [LieRingModule H N] [LieModule K H N]

/-- An endomorphism shifts weights by `α` exactly when it has Cartan commutator `α`. -/
theorem shifts_iff_cartan (hM : WeightSemisimple K H M) (α : H →ₗ[K] K) (f : Module.End K M) :
    Shifts α f ↔ ∀ h : H, (LieModule.toEnd K H M h).comp f =
      f.comp (LieModule.toEnd K H M h) + α h • f := by
  constructor
  · intro hf h
    apply linearMap_ext_weight hM
    intro χ x
    have hx := (LieModule.mem_weightSpace χ x.val).mp x.property h
    have hy := (LieModule.mem_weightSpace (α + χ) (f x.val)).mp (hf χ x) h
    change ⁅h, f x.val⁆ = f ⁅h, x.val⁆ + α h • f x.val
    rw [hy, hx, map_smul, LinearMap.add_apply, add_smul, add_comm]
  · intro hf χ x
    rw [LieModule.mem_weightSpace]
    intro h
    have hx := (LieModule.mem_weightSpace χ x.val).mp x.property h
    have he := LinearMap.congr_fun (hf h) x.val
    change ⁅h, f x.val⁆ = f ⁅h, x.val⁆ + α h • f x.val at he
    rw [he, hx, map_smul, LinearMap.add_apply, add_smul, add_comm]

variable (hM : WeightSemisimple K H M) (hN : WeightSemisimple K H N)

include hM hN in
/-- A weight shift on the first tensor factor has the same shift on the tensor product. -/
theorem map_left_shifts (α : H →ₗ[K] K) (f : Module.End K M) (hf : Shifts α f) :
    Shifts α (TensorProduct.map f (LinearMap.id (M := N))) := by
  apply (shifts_iff_cartan (hM.tensor hN) α _).mpr
  intro h
  apply TensorProduct.ext'
  intro m n
  have he := LinearMap.congr_fun ((shifts_iff_cartan hM α f).mp hf h) m
  change ⁅h, f m⁆ = f ⁅h, m⁆ + α h • f m at he
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LieModule.toEnd_apply_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.LieModule.lie_tmul_right, map_add, he, TensorProduct.add_tmul,
    TensorProduct.smul_tmul']
  abel

include hM hN in
/-- A weight shift on the second tensor factor has the same shift on the tensor product. -/
theorem map_right_shifts (α : H →ₗ[K] K) (g : Module.End K N) (hg : Shifts α g) :
    Shifts α (TensorProduct.map (LinearMap.id (M := M)) g) := by
  apply (shifts_iff_cartan (hM.tensor hN) α _).mpr
  intro h
  apply TensorProduct.ext'
  intro m n
  have he := LinearMap.congr_fun ((shifts_iff_cartan hN α g).mp hg h) n
  change ⁅h, g n⁆ = g ⁅h, n⁆ + α h • g n at he
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LieModule.toEnd_apply_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.LieModule.lie_tmul_right, map_add, he, TensorProduct.tmul_add,
    TensorProduct.tmul_smul]
  abel

variable {L : Type*} [LieRing L] [LieAlgebra K L]
  [Module (UniversalEnvelopingAlgebra K L) M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [Module (UniversalEnvelopingAlgebra K L) N] [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

include hM hN in
/-- The diagonal action of a Lie generator shifts weights on the tensor product by its common shift. -/
theorem generator_shifts (x : L) (α : H →ₗ[K] K)
    (hX : Shifts α (EnvelopingHomogeneous.generator M x))
    (hY : Shifts α (EnvelopingHomogeneous.generator N x)) :
    letI := tensorEnvelopingModule (K := K) (L := L) (M := M) (N := N)
    letI := tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := M) (N := N)
    letI := tensorEnvelopingModule_smulCommClass (K := K) (L := L) (M := M) (N := N)
    Shifts α (EnvelopingHomogeneous.generator (M ⊗[K] N) x) := by
  letI := tensorEnvelopingModule (K := K) (L := L) (M := M) (N := N)
  letI := tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := M) (N := N)
  letI := tensorEnvelopingModule_smulCommClass (K := K) (L := L) (M := M) (N := N)
  have he : EnvelopingHomogeneous.generator (M ⊗[K] N) x =
      TensorProduct.map (EnvelopingHomogeneous.generator M x) LinearMap.id +
      TensorProduct.map LinearMap.id (EnvelopingHomogeneous.generator N x) := by
    apply TensorProduct.ext'
    intro m n
    change UniversalEnvelopingAlgebra.ι K x • (m ⊗ₜ[K] n) =
      _ ⊗ₜ[K] n + m ⊗ₜ[K] _
    exact tensorEnvelopingModule_iota_tmul x m n
  rw [he]
  intro χ v
  exact (LieModule.weightSpace (M ⊗[K] N) (α + χ)).add_mem
    (map_left_shifts hM hN α _ hX χ v) (map_right_shifts hM hN α _ hY χ v)

end BGG.EnvelopingWeightTensor

attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
