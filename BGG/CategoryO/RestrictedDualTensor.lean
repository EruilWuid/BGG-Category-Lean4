import BGG.CategoryO.RestrictedDualWeights
import BGG.Weight.RestrictedDualFunctor
import BGG.Lie.FiniteRepresentationCartan
import BGG.Weight.Tensor
import Mathlib.LinearAlgebra.Contraction
import BGG.Weight.FiniteBasis
/-! Restricted transpose dual of a tensor with a finite-dimensional factor. -/
noncomputable section
namespace BGG.RestrictedDualTensor
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L E M : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  [AddCommGroup E] [Module K E] [LieRingModule L E] [LieModule K L E] [Module.Finite K E]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  (τ : LieAntiInvolution K L) (hL : WeightSemisimple K H L)


/-- The transpose pairing on pure tensors, as a Lie-equivariant map into the full dual. -/
def fullMap :
  letI := τ.dualLieRingModule (M:=E)
  letI := τ.dualLieModule (M:=E)
  letI := τ.dualLieRingModule (M:=M)
  letI := τ.dualLieModule (M:=M)
  letI := τ.dualLieRingModule (M:=E ⊗[K] M)
  letI := τ.dualLieModule (M:=E ⊗[K] M)
  Module.Dual K E ⊗[K] (τ.weightDualSubmodule (M:=M) H hL) →ₗ⁅K,L⁆
    Module.Dual K (E ⊗[K] M) := by
  letI := τ.dualLieRingModule (M:=E)
  letI := τ.dualLieModule (M:=E)
  letI := τ.dualLieRingModule (M:=M)
  letI := τ.dualLieModule (M:=M)
  letI := τ.dualLieRingModule (M:=E ⊗[K] M)
  letI := τ.dualLieModule (M:=E ⊗[K] M)
  let W := τ.weightDualSubmodule (M:=M) H hL
  let f : (Module.Dual K E ⊗[K] W) →ₗ[K] Module.Dual K (E ⊗[K] M) := (TensorProduct.dualDistrib K E M).comp
    (TensorProduct.map (LinearMap.id (R:=K) (M:=Module.Dual K E)) W.incl.toLinearMap)
  refine { f with map_lie' := ?_ }
  intro x t; change f (LieModule.toEnd K L (Module.Dual K E ⊗[K] W) x t) = LieModule.toEnd K L (Module.Dual K (E ⊗[K] M)) x (f t)
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul φ ψ =>
    apply TensorProduct.ext'
    intro e m
    change f ⁅x,φ ⊗ₜ[K] ψ⁆ (e ⊗ₜ[K] m) = ⁅x,f (φ ⊗ₜ[K] ψ)⁆ (e ⊗ₜ[K] m)
    rw [TensorProduct.LieModule.lie_tmul_right,map_add,LinearMap.add_apply,τ.dual_lie_apply,
      TensorProduct.LieModule.lie_tmul_right,map_add]
    change (⁅x,φ⁆ e) * ψ.val m + φ e * ((⁅x,ψ⁆ : W).val m) =
      φ ⁅τ.toLinearMap x,e⁆ * ψ.val m + φ e * ψ.val ⁅τ.toLinearMap x,m⁆
    rw [τ.dual_lie_apply]
    change _ + φ e * (⁅x,ψ.val⁆ m) = _; rw [τ.dual_lie_apply]

/-- The pairing lands in the actual restricted tensor dual, by weight semisimplicity of its source. -/
def comparison :
  letI := τ.dualLieRingModule (M:=E)
  letI := τ.dualLieModule (M:=E)
  letI := τ.dualLieRingModule (M:=M)
  letI := τ.dualLieModule (M:=M)
  letI := τ.dualLieRingModule (M:=E ⊗[K] M)
  letI := τ.dualLieModule (M:=E ⊗[K] M)
  Module.Dual K E ⊗[K] (τ.weightDualSubmodule (M:=M) H hL) →ₗ⁅K,L⁆
    τ.weightDualSubmodule (M:=E ⊗[K] M) H hL := by
  letI := τ.dualLieRingModule (M:=E)
  letI := τ.dualLieModule (M:=E)
  letI := τ.dualLieRingModule (M:=M)
  letI := τ.dualLieModule (M:=M)
  letI := τ.dualLieRingModule (M:=E ⊗[K] M)
  letI := τ.dualLieModule (M:=E ⊗[K] M)
  let W := τ.weightDualSubmodule (M:=M) H hL
  let f := fullMap (E:=E) (M:=M) H τ hL
  apply LieModuleHom.codRestrict _ f
  have hs : WeightSemisimple K H (Module.Dual K E ⊗[K] W) :=
    (FiniteRepresentation.weightSemisimple (M:=Module.Dual K E) H).tensor (τ.weightDual_weightSemisimple H hL)
  have hb : (⊤ : Submodule K (Module.Dual K E ⊗[K] W)) ≤
      (ordinaryWeightPart (V:=Module.Dual K (E ⊗[K] M)) H).comap f.toLinearMap := by
    rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr hs]
    apply iSup_le
    intro χ v hv
    apply (le_iSup (fun χ : H →ₗ[K] K => (LieModule.weightSpace (Module.Dual K (E ⊗[K] M)) χ).toSubmodule) χ)
    exact (weightSpaceMap (f.restrictLie H) χ ⟨v,hv⟩).property
  exact fun t => hb (by trivial)

theorem comparison_tmul (φ : Module.Dual K E) (ψ : τ.weightDualSubmodule (M:=M) H hL) (e : E) (m : M) :
    ((comparison H τ hL (φ ⊗ₜ[K] ψ)).val) (e ⊗ₜ[K] m) = φ e * ψ.val m := rfl

/-- Evaluation of the finite-factor tensor--Hom isomorphism agrees with the canonical pairing. -/
theorem evaluate (t : Module.Dual K E ⊗[K] (τ.weightDualSubmodule (M:=M) H hL)) (e : E) (m : M) :
    (dualTensorHomEquiv K E _ t e).val m = (comparison H τ hL t).val (e ⊗ₜ[K] m) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,LieSubmodule.coe_add,ha,hb]
  | tmul φ ψ => rfl

theorem comparison_injective : Function.Injective (comparison (E:=E) (M:=M) H τ hL) := by
  intro a b he
  apply (dualTensorHomEquiv K E _).injective
  apply LinearMap.ext
  intro e
  apply Subtype.ext
  apply LinearMap.ext
  intro m
  rw [evaluate H τ hL,evaluate H τ hL,he]

/-- Slice a functional on E tensor M at a fixed vector of E. -/
def slice (e : E) : Module.Dual K (E ⊗[K] M) →ₗ[K] Module.Dual K M where
  toFun φ := φ.comp (TensorProduct.mk K E M e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Slicing a restricted functional at a finite-factor eigenvector retains finite weight support. -/
theorem slice_mem (hτ : ∀ h : H, τ.toLinearMap h = h) (e : E) (η : H →ₗ[K] K)
    (he : ∀ h : H, ⁅h,e⁆ = η h • e) (φ : τ.weightDualSubmodule (M:=E ⊗[K] M) H hL) :
    slice e φ.val ∈ τ.weightDualSubmodule (M:=M) H hL := by
  letI := τ.dualLieRingModule (M:=E)
  letI := τ.dualLieModule (M:=E)
  letI := τ.dualLieRingModule (M:=M)
  letI := τ.dualLieModule (M:=M)
  letI := τ.dualLieRingModule (M:=E ⊗[K] M)
  letI := τ.dualLieModule (M:=E ⊗[K] M)
  have hle : ordinaryWeightPart (V:=Module.Dual K (E ⊗[K] M)) H ≤
      (ordinaryWeightPart (V:=Module.Dual K M) H).comap (slice e) := by
    apply iSup_le; intro χ f hf
    apply (le_iSup (fun α : H →ₗ[K] K => (LieModule.weightSpace (Module.Dual K M) α).toSubmodule) (χ-η))
    change f ∈ LieModule.weightSpace (Module.Dual K (E ⊗[K] M)) χ at hf; change slice e f ∈ LieModule.weightSpace (Module.Dual K M) (χ-η); rw [LieModule.mem_weightSpace] at hf ⊢
    intro h
    apply LinearMap.ext; intro m
    have hv := congrArg (fun l : Module.Dual K (E ⊗[K] M) => l (e ⊗ₜ[K] m)) (hf h)
    change ⁅(h:L),f⁆ (e ⊗ₜ[K] m) = χ h * f (e ⊗ₜ[K] m) at hv
    rw [τ.dual_lie_apply,hτ h,TensorProduct.LieModule.lie_tmul_right,map_add] at hv
    have he' : ⁅(h:L),e⁆ = η h • e := he h
    rw [he',← TensorProduct.smul_tmul',map_smul,smul_eq_mul] at hv
    change ⁅(h:L),slice e f⁆ m = (χ h - η h) * f (e ⊗ₜ[K] m)
    rw [τ.dual_lie_apply,hτ h]
    change f (e ⊗ₜ[K] ⁅(h:L),m⁆) = _
    linear_combination hv
  exact hle φ.property

/-- Every restricted tensor functional is recovered from finitely many slices along a weight basis. -/
theorem comparison_surjective (hτ : ∀ h : H, τ.toLinearMap h = h) :
    Function.Surjective (comparison (E:=E) (M:=M) H τ hL) := by
  classical
  obtain ⟨b,η,hb⟩ := (FiniteRepresentation.weightSemisimple (M:=E) H).exists_fin_weightBasis
  intro φ
  let ψ (i : Fin (finrank K E)) : τ.weightDualSubmodule (M:=M) H hL :=
    ⟨slice (b i) φ.val,slice_mem H τ hL hτ (b i) (η i) (hb i) φ⟩
  refine ⟨∑ i, b.coord i ⊗ₜ[K] ψ i,?_⟩
  apply Subtype.ext
  apply TensorProduct.ext'
  intro e m
  have ev : ∀ t : Module.Dual K E ⊗[K] (τ.weightDualSubmodule (M:=M) H hL),
      (comparison H τ hL t).val (e ⊗ₜ[K] m) = (dualTensorHomEquiv K E _ t e).val m :=
    fun t => (evaluate H τ hL t e m).symm
  rw [ev]
  have hs := congrArg (fun v : E => φ.val (v ⊗ₜ[K] m)) (b.sum_repr e)
  simpa [-Basis.sum_repr,map_sum,LinearMap.sum_apply,ψ,slice,Basis.coord_apply,TensorProduct.sum_tmul,
    ← TensorProduct.smul_tmul',smul_eq_mul] using hs

/-- The actual Lie-module isomorphism for the finite-factor restricted tensor dual. -/
def equiv (hτ : ∀ h : H, τ.toLinearMap h = h) :
  letI := τ.dualLieRingModule (M:=E)
  letI := τ.dualLieModule (M:=E)
  letI := τ.dualLieRingModule (M:=M)
  letI := τ.dualLieModule (M:=M)
  letI := τ.dualLieRingModule (M:=E ⊗[K] M)
  letI := τ.dualLieModule (M:=E ⊗[K] M)
  Module.Dual K E ⊗[K] (τ.weightDualSubmodule (M:=M) H hL) ≃ₗ⁅K,L⁆
    τ.weightDualSubmodule (M:=E ⊗[K] M) H hL := by
  letI := τ.dualLieRingModule (M:=E); letI := τ.dualLieModule (M:=E); letI := τ.dualLieRingModule (M:=M); letI := τ.dualLieModule (M:=M); letI := τ.dualLieRingModule (M:=E ⊗[K] M); letI := τ.dualLieModule (M:=E ⊗[K] M); let e := Equiv.ofBijective (comparison (E:=E) (M:=M) H τ hL) ⟨comparison_injective H τ hL,comparison_surjective H τ hL hτ⟩
  exact { (comparison H τ hL) with invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv }
end BGG.RestrictedDualTensor
