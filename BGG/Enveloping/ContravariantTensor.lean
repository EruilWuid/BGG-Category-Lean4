import BGG.Enveloping.ContravariantForm
import BGG.Enveloping.TensorAction
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! Tensor products of contravariant forms in arbitrary dimension (§3.14(c)). -/
noncomputable section
namespace BGG.ContravariantForm
open Module LinearMap
open scoped TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- No finite-dimensionality hypothesis is needed on either factor. -/
theorem tensor_separating (b : LinearMap.BilinForm K M) (c : LinearMap.BilinForm K N)
    (hb : b.SeparatingLeft) (hc : c.SeparatingLeft) : (b.tmul c).SeparatingLeft := by
  let d := Module.Free.chooseBasis K N
  let q := TensorProduct.equivFinsuppOfBasisRight (M := M) d
  let p (u : M) : M ⊗[K] N →ₗ[K] N :=
    (TensorProduct.lid K N).toLinearMap.comp ((b.flip u).rTensor N)
  have hp (u x : M) (y : N) : p u (x ⊗ₜ[K] y) = b x u • y := by
    simp [p]
  have hpair (t : M ⊗[K] N) (u : M) (v : N) :
      (b.tmul c) t (u ⊗ₜ[K] v) = c (p u t) v := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
    | tmul x y =>
      change c y v • b x u = c (p u (x ⊗ₜ[K] y)) v
      rw [hp,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  have hcoord (t : M ⊗[K] N) (u : M) (i : Module.Free.ChooseBasisIndex K N) :
      b (q t i) u = d.repr (p u t) i := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,Finsupp.add_apply,LinearMap.add_apply,hx,hy]
    | tmul x y =>
      rw [hp,TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply (𝒞 := d),
        map_smul,LinearMap.smul_apply,map_smul,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  intro t ht
  have hz (u : M) : p u t = 0 := hc _ (fun v => (hpair t u v).symm.trans (ht _))
  apply q.injective
  rw [map_zero]
  ext i
  exact hb _ (fun u => by rw [hcoord,hz,map_zero,Finsupp.zero_apply])

variable {L : Type*} [LieRing L] [LieAlgebra K L]
    [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
    [Module (UniversalEnvelopingAlgebra K L) N]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]
    {τ : LieAntiInvolution K L}
variable (B : ContravariantForm (M := M) τ) (C : ContravariantForm (M := N) τ)
attribute [local instance] tensorEnvelopingModule tensorEnvelopingModule_isScalarTower
  tensorEnvelopingModule_smulCommClass

/-- The product form for the diagonal action. -/
def tensor : ContravariantForm (M := M ⊗[K] N) τ where
  bilin := B.bilin.tmul C.bilin
  symmetric := by
    have hb : LinearMap.IsSymm B.bilin := ⟨B.symmetric⟩
    have hc : LinearMap.IsSymm C.bilin := ⟨C.symmetric⟩
    exact (LinearMap.IsSymm.tmul hb hc).eq
  contravariant := by
    apply IsContravariant.of_lie
    intro l x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [smul_add,map_add,LinearMap.add_apply,hu,hv]
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [smul_add,map_add,LinearMap.add_apply,hu,hv]
      | tmul u v =>
        simp only [tensorEnvelopingModule_iota_tmul,map_add,LinearMap.add_apply]
        change C.bilin b v • B.bilin (UniversalEnvelopingAlgebra.ι K l • a) u +
          C.bilin (UniversalEnvelopingAlgebra.ι K l • b) v • B.bilin a u =
          C.bilin b v • B.bilin a (UniversalEnvelopingAlgebra.ι K (τ.toLinearMap l) • u) +
          C.bilin b (UniversalEnvelopingAlgebra.ι K (τ.toLinearMap l) • v) • B.bilin a u
        rw [B.contravariant,C.contravariant,τ.envelopingHom_ι,MulOpposite.unop_op]

theorem tensor_apply (x y : M) (u v : N) :
    (B.tensor C).bilin (x ⊗ₜ[K] u) (y ⊗ₜ[K] v) = B.bilin x y * C.bilin u v :=
  mul_comm _ _

theorem tensor_nondegenerate (hb : B.bilin.Nondegenerate) (hc : C.bilin.Nondegenerate) :
    (B.tensor C).bilin.Nondegenerate := by
  have h := tensor_separating B.bilin C.bilin hb.1 hc.1
  exact ⟨h,fun x hx => h x (fun y => ((B.tensor C).symmetric x y).trans (hx y))⟩

end BGG.ContravariantForm
