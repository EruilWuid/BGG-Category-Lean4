import BGG.CategoryO.Projective
import BGG.CategoryO.TensorFinite
import Mathlib.LinearAlgebra.Dimension.LinearMap

noncomputable section
namespace BGG
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] LinearMap.instSMul LinearMap.instDistribMulAction
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
variable {K L E M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

/-- Extension of a scalar-linear intertwiner from Lie generators to U(g). -/
def envelopingMapOfIota (f : M →ₗ[K] N)
    (hf : ∀ x : L, ∀ m, f (UniversalEnvelopingAlgebra.ι K x • m) =
      UniversalEnvelopingAlgebra.ι K x • f m) :
    M →ₗ[UniversalEnvelopingAlgebra K L] N := by
  refine { f.toAddHom with map_smul' := ?_ }
  intro a m
  apply enveloping_induction (C:=fun a => ∀ m, f (a • m) = a • f m) ?_ ?_ ?_ ?_ a m
  · intro r m; simp only [algebraMap_smul, map_smul]
  · exact hf
  · intro a b ha hb m; simp only [mul_smul, ha, hb]
  · intro a b ha hb m; simp only [add_smul, map_add, ha, hb]

/-- The usual internal Hom representation, with the commutator Lie action. -/
@[reducible] def internalHomEnvelopingModule :
    Module (UniversalEnvelopingAlgebra K L) (E →ₗ[K] M) := by
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  exact envelopingModule (LieModule.toEnd K L (E →ₗ[K] M))

theorem internalHomEnvelopingModule_tower :
    letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=M)
    IsScalarTower K (UniversalEnvelopingAlgebra K L) (E →ₗ[K] M) := by
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  exact envelopingModule_isScalarTower (LieModule.toEnd K L (E →ₗ[K] M))

theorem internalHomEnvelopingModule_comm :
    letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=M)
    SMulCommClass (UniversalEnvelopingAlgebra K L) K (E →ₗ[K] M) := by
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=M)
  exact (envelopingModule_smulCommClass (LieModule.toEnd K L (E →ₗ[K] M))).symm

theorem internalHom_iota_apply (x : L) (f : E →ₗ[K] M) (e : E) :
    letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=M)
    (UniversalEnvelopingAlgebra.ι K x • f) e =
      UniversalEnvelopingAlgebra.ι K x • f e - f (UniversalEnvelopingAlgebra.ι K x • e) := by
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=M)
  change (envelopingModule (LieModule.toEnd K L (E →ₗ[K] M))).smul _ f e = _
  rw [envelopingModule_ι_smul]
  rfl

/-- Internal Hom acts covariantly by postcomposition. -/
def internalHomPostcompose (q : M →ₗ[UniversalEnvelopingAlgebra K L] N) :
    letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=M)
    letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=N)
    (E →ₗ[K] M) →ₗ[UniversalEnvelopingAlgebra K L] (E →ₗ[K] N) := by
  letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=M)
  letI := internalHomEnvelopingModule_tower (K:=K) (L:=L) (E:=E) (M:=M)
  letI := internalHomEnvelopingModule_comm (K:=K) (L:=L) (E:=E) (M:=M)
  letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=N)
  letI := internalHomEnvelopingModule_tower (K:=K) (L:=L) (E:=E) (M:=N)
  letI := internalHomEnvelopingModule_comm (K:=K) (L:=L) (E:=E) (M:=N)
  apply envelopingMapOfIota ((q.restrictScalars K).compRight K)
  intro x f
  ext e
  simp only [LinearMap.compRight_apply, LinearMap.comp_apply, internalHom_iota_apply, map_sub]
  change q (_ • f e) - q (f (_ • e)) = _ • q (f e) - q (f (_ • e))
  rw [map_smul]

/-- Internal Hom preserves surjections, since vector-space surjections split linearly. -/
theorem internalHomPostcompose_surjective (q : M →ₗ[UniversalEnvelopingAlgebra K L] N)
    (hq : Function.Surjective q) :
    letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=M)
    letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=N)
    Function.Surjective (internalHomPostcompose (E:=E) q) := by
  obtain ⟨s,hs⟩ := (q.restrictScalars K).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq)
  intro f
  refine ⟨s.comp f, ?_⟩
  ext e
  exact LinearMap.congr_fun hs (f e)

/-- Currying an equivariant map for the diagonal tensor action. -/
def tensorHomCurry
    (f : letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=E) (N:=M)
      E ⊗[K] M →ₗ[UniversalEnvelopingAlgebra K L] N) :
    letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=N)
    M →ₗ[UniversalEnvelopingAlgebra K L] (E →ₗ[K] N) := by
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=E) (N:=M)
  letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=E) (N:=M)
  letI := tensorEnvelopingModule_smulCommClass (K:=K) (L:=L) (M:=E) (N:=M)
  letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=N)
  letI := internalHomEnvelopingModule_tower (K:=K) (L:=L) (E:=E) (M:=N)
  letI := internalHomEnvelopingModule_comm (K:=K) (L:=L) (E:=E) (M:=N)
  apply envelopingMapOfIota (TensorProduct.curry (f.restrictScalars K)).flip
  intro x m
  ext e
  change f (e ⊗ₜ[K] (UniversalEnvelopingAlgebra.ι K x • m)) =
    (UniversalEnvelopingAlgebra.ι K x • (TensorProduct.curry (f.restrictScalars K)).flip m) e
  rw [internalHom_iota_apply]
  have hh := f.map_smul (UniversalEnvelopingAlgebra.ι K x) (e ⊗ₜ[K] m)
  rw [tensorEnvelopingModule_iota_tmul, map_add] at hh
  change f (e ⊗ₜ[K] (_ • m)) = _ • f (e ⊗ₜ[K] m) - f ((_ • e) ⊗ₜ[K] m)
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hh)

/-- Uncurrying an equivariant map for the usual internal Hom action. -/
def tensorHomUncurry
    (s : letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=N)
      M →ₗ[UniversalEnvelopingAlgebra K L] (E →ₗ[K] N)) :
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=E) (N:=M)
    E ⊗[K] M →ₗ[UniversalEnvelopingAlgebra K L] N := by
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=E) (N:=M)
  letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=E) (N:=M)
  letI := tensorEnvelopingModule_smulCommClass (K:=K) (L:=L) (M:=E) (N:=M)
  letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=N)
  letI := internalHomEnvelopingModule_tower (K:=K) (L:=L) (E:=E) (M:=N)
  letI := internalHomEnvelopingModule_comm (K:=K) (L:=L) (E:=E) (M:=N)
  let f := TensorProduct.lift (s.restrictScalars K).flip
  apply envelopingMapOfIota f
  intro x t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  | tmul e m =>
    rw [tensorEnvelopingModule_iota_tmul, map_add]
    change s m (UniversalEnvelopingAlgebra.ι K x • e) +
      s (UniversalEnvelopingAlgebra.ι K x • m) e = UniversalEnvelopingAlgebra.ι K x • s m e
    rw [s.map_smul, internalHom_iota_apply]
    abel
end BGG
attribute [instance] LinearMap.instSMul LinearMap.instDistribMulAction
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction




