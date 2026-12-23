import BGG.Enveloping.WeightTensor
import BGG.Enveloping.WeightedComplex
import BGG.Enveloping.TensorProjectiveResolution

/-! The diagonal tensor functor carries the compatible weights on terms and complexes. -/

noncomputable section

namespace BGG.EnvelopingTensorWeights

open CategoryTheory EnvelopingWeightedComplex
open scoped ModuleCat.Algebra TensorProduct
attribute [local instance] EnvelopingTensorHom.tensorAdditive
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction

universe u v

variable {K H L : Type u} [Field K] [LieRing H] [LieAlgebra K H]
  [LieRing.IsNilpotent H] [LieRing L] [LieAlgebra K L]
variable {I : Type v} {b : Module.Basis I K L} {χ : I → H →ₗ[K] K}
variable {X Y Z : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private def scalarEquiv (X Y : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) :
    (EnvelopingTensorHom.tensorFunctor X).obj Y ≃ₗ[K] (X ⊗[K] Y) where
  toFun z := z
  invFun z := z
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r z := by
    letI := tensorEnvelopingModule (K := K) (L := L) (M := X) (N := Y)
    letI := tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := X) (N := Y)
    let v : X ⊗[K] Y := z
    change (algebraMap K (UniversalEnvelopingAlgebra K L) r) • v = r • v
    exact algebraMap_smul (UniversalEnvelopingAlgebra K L) r v

private def tensorLieRing (A : Term b χ X) (B : Term b χ Y) :
    LieRingModule H ((EnvelopingTensorHom.tensorFunctor X).obj Y) := by
  letI := A.lieRing
  letI := A.lie
  letI := B.lieRing
  letI := B.lie
  change LieRingModule H (X ⊗[K] Y)
  infer_instance

private def tensorLieModule (A : Term b χ X) (B : Term b χ Y) :
    letI := tensorLieRing A B
    LieModule K H ((EnvelopingTensorHom.tensorFunctor X).obj Y) := by
  letI := A.lieRing
  letI := A.lie
  letI := B.lieRing
  letI := B.lie
  letI := tensorLieRing A B
  let e := scalarEquiv X Y
  constructor
  · intro c h z
    apply e.injective
    change ⁅c • h, e z⁆ = e (c • ⁅h,z⁆)
    rw [map_smul]
    exact smul_lie c h (e z)
  · intro c h z
    apply e.injective
    change ⁅h,e (c • z)⁆ = e (c • ⁅h,z⁆)
    simp only [map_smul, lie_smul] <;> rfl

/-- The two Cartan actions and common root shifts give compatible weights on the actual tensor term. -/
def term (A : Term b χ X) (B : Term b χ Y) :
    Term b χ ((EnvelopingTensorHom.tensorFunctor X).obj Y) := by
  letI := A.lieRing
  letI := A.lie
  letI := B.lieRing
  letI := B.lie
  letI := tensorLieRing A B
  letI := tensorLieModule A B
  let e := scalarEquiv X Y
  refine
    { lieRing := tensorLieRing A B
      lie := tensorLieModule A B
      semisimple := ?_
      shifts := ?_ }
  · let f : (X ⊗[K] Y) →ₗ⁅K,H⁆ (EnvelopingTensorHom.tensorFunctor X).obj Y :=
      { __ := e.symm.toLinearMap
        map_lie' {_ _} := rfl }
    exact (A.semisimple.tensor B.semisimple).of_surjective f e.symm.surjective
  · intro i μ z
    have hz : e z.val ∈ LieModule.weightSpace (X ⊗[K] Y) μ := by
      rw [LieModule.mem_weightSpace]
      intro h
      change e ⁅h, z.val⁆ = μ h • e z.val
      rw [(LieModule.mem_weightSpace μ z.val).mp z.property h, map_smul]
    have hg := EnvelopingWeightTensor.generator_shifts A.semisimple B.semisimple (b i) (χ i)
      (A.shifts i) (B.shifts i) μ ⟨e z.val, hz⟩
    rw [LieModule.mem_weightSpace] at hg ⊢
    intro h
    apply e.injective
    rw [map_smul]
    exact hg h

/-- The actual tensor Cartan action obeys the usual rule on pure tensors. -/
theorem lie_tensorPure (A : Term b χ X) (B : Term b χ Y) (h : H) (x : X) (y : Y) :
    letI := A.lieRing; letI := B.lieRing; letI := (term A B).lieRing
    ⁅h, EnvelopingTensorCohomology.tensorPure X Y x y⁆ =
      EnvelopingTensorCohomology.tensorPure X Y ⁅h,x⁆ y +
        EnvelopingTensorCohomology.tensorPure X Y x ⁅h,y⁆ := by
  letI := A.lieRing
  letI := A.lie
  letI := B.lieRing
  letI := B.lie
  exact TensorProduct.LieModule.lie_tmul_right h x y

/-- Cartan equivariance of a map out of a tensor term may be checked on pure tensors. -/
theorem preserves_of_tensorPure (A : Term b χ X) (B : Term b χ Y) (C : Term b χ Z)
    (f : (EnvelopingTensorHom.tensorFunctor X).obj Y ⟶ Z)
    (hf : letI := (term A B).lieRing; letI := C.lieRing
      ∀ (h : H) (x : X) (y : Y), f.hom ⁅h, EnvelopingTensorCohomology.tensorPure X Y x y⁆ =
        ⁅h, f.hom (EnvelopingTensorCohomology.tensorPure X Y x y)⁆) :
    Preserves (term A B) C f := by
  letI := A.lieRing
  letI := A.lie
  letI := B.lieRing
  letI := B.lie
  letI := C.lieRing
  letI := (term A B).lieRing
  apply preserves_of_lie
  intro h z
  induction z using TensorProduct.induction_on with
  | zero => simp only [lie_zero, map_zero]
  | add x y hx hy => simp only [lie_add, map_add, hx, hy]
  | tmul x y => exact hf h x y

private theorem lie_of_preserves (A : Term b χ Y) (B : Term b χ Z) (f : Y ⟶ Z) (hf : Preserves A B f) :
    letI := A.lieRing; letI := B.lieRing
    ∀ (h : H) (y : Y), f.hom ⁅h,y⁆ = ⁅h,f.hom y⁆ := by
  letI := A.lieRing
  letI := A.lie
  letI := B.lieRing
  letI := B.lie
  intro h y
  let fK := f.hom.restrictScalars K
  have he : fK.comp (LieModule.toEnd K H Y h) = (LieModule.toEnd K H Z h).comp fK := by
    apply linearMap_ext_weight A.semisimple
    intro μ x
    have hx := (LieModule.mem_weightSpace μ x.val).mp x.property h
    have hfx : fK x.val ∈ LieModule.weightSpace Z μ := by simpa only [zero_add] using hf μ x
    have hz := (LieModule.mem_weightSpace μ (fK x.val)).mp hfx h
    change fK ⁅h,x.val⁆ = ⁅h,fK x.val⁆
    rw [hx, map_smul, hz]
  exact LinearMap.congr_fun he y

/-- Tensoring a weight-preserving morphism with the identity preserves weights. -/
theorem map_preserves (A : Term b χ X) (B : Term b χ Y) (C : Term b χ Z)
    (f : Y ⟶ Z) (hf : Preserves B C f) :
    Preserves (term A B) (term A C) ((EnvelopingTensorHom.tensorFunctor X).map f) := by
  letI := A.lieRing
  letI := A.lie
  letI := B.lieRing
  letI := B.lie
  letI := C.lieRing
  letI := C.lie
  apply preserves_of_lie
  intro h z
  let p : (X ⊗[K] Y) →ₗ[K] (X ⊗[K] Z) := TensorProduct.map LinearMap.id (f.hom.restrictScalars K)
  have he : p.comp (LieModule.toEnd K H (X ⊗[K] Y) h) =
      (LieModule.toEnd K H (X ⊗[K] Z) h).comp p := by
    apply TensorProduct.ext'
    intro x y
    simp only [p, LinearMap.comp_apply, LieModule.toEnd_apply_apply, TensorProduct.LieModule.lie_tmul_right,
      map_add, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.restrictScalars_apply,
      lie_of_preserves B C f hf h]
  exact LinearMap.congr_fun he z

/-- Applying the actual diagonal tensor functor to weighted chains gives weighted chains. -/
def complex {C : ChainComplex (ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) ℕ}
    (A : Term b χ X) (B : Weights b χ C) : Weights b χ
      (((EnvelopingTensorHom.tensorFunctor X).mapHomologicalComplex (ComplexShape.down ℕ)).obj C) where
  term i := term A (B.term i)
  differential i j := map_preserves A (B.term i) (B.term j) (C.d i j) (B.differential i j)

end BGG.EnvelopingTensorWeights

attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
