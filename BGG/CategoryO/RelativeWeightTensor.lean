import BGG.CategoryO.RelativeWeightPart
import BGG.Enveloping.TensorCohomology
import BGG.Weight.Tensor

/-! Diagonal tensor and the weight part of internal Hom in the ambient Cartan-weight category. -/

noncomputable section

namespace BGG.RelativeWeightTensor

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling RelativeWeightProjective
open scoped ModuleCat.Algebra TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => AmbientWeightCategory H
local notation "J" => RelativeWeightModules.inclusion K L H

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

/-- The ordinary diagonal tensor of two ambient weight modules is again a weight module. -/
theorem tensor_property (E X : W) : RelativeWeightModules.property K L H
    ((EnvelopingTensorHom.tensorFunctor E.obj).obj X.obj) := by
  let Q := (EnvelopingTensorHom.tensorFunctor E.obj).obj X.obj
  let : LieRingModule L Q := RelativeWeightModules.envelopingLieRing K L Q
  let : LieModule K L Q := RelativeWeightModules.envelopingLieModule K L Q
  letI := tensorEnvelopingModule (K := K) (L := L) (M := E.obj) (N := X.obj)
  letI := tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := E.obj) (N := X.obj)
  let e : (E.obj ⊗[K] X.obj) →ₗ⁅K,H⁆ Q :=
    { toFun := fun z => z
      map_add' := fun _ _ => rfl
      map_smul' := fun a z => (algebraMap_smul U a z).symm
      map_lie' := by
        intro h z
        change (⁅h,z⁆ : E.obj ⊗[K] X.obj) = _
        change ⁅h,z⁆ = UniversalEnvelopingAlgebra.ι K (h:L) • z
        induction z using TensorProduct.induction_on with
        | zero => rw [lie_zero,smul_zero]
        | tmul e x =>
          rw [TensorProduct.LieModule.lie_tmul_right,tensorEnvelopingModule_iota_tmul]
          rfl
        | add x y hx hy => rw [lie_add,smul_add,hx,hy] }
  exact (WeightSemisimple.tensor E.property X.property).of_surjective e (fun x => ⟨x,rfl⟩)

/-- Tensor on the left, with the unchanged actual diagonal action on underlying modules. -/
def tensorFunctor (E : W) : W ⥤ W :=
  (RelativeWeightModules.property K L H).lift ((J) ⋙ EnvelopingTensorHom.tensorFunctor E.obj)
    (tensor_property H E)

/-- Internal Hom followed by its Cartan weight part. -/
def homFunctor (E : W) : W ⥤ W :=
  (J) ⋙ EnvelopingTensorHom.homFunctor E.obj ⋙ RelativeWeightPart.functor H

/-- The ambient weight tensor and restricted internal Hom are adjoint on maps. -/
def homEquiv (E X Y : W) : ((tensorFunctor H E).obj X ⟶ Y) ≃ (X ⟶ (homFunctor H E).obj Y) :=
  (show ((tensorFunctor H E).obj X ⟶ Y) ≃
      ((EnvelopingTensorHom.tensorFunctor E.obj).obj X.obj ⟶ Y.obj) from
    { toFun := fun f => f.hom
      invFun := fun f => ObjectProperty.homMk f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans
    ((EnvelopingTensorHom.homEquiv E.obj X.obj Y.obj).trans
      (RelativeWeightPart.homEquiv H X ((EnvelopingTensorHom.homFunctor E.obj).obj Y.obj)))

/-- The usual tensor–Hom adjunction restricts to the ambient Cartan-weight category. -/
def adjunction (E : W) : tensorFunctor H E ⊣ homFunctor H E :=
  Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv H E
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply ObjectProperty.hom_ext
      let j := RelativeWeightPart.inclusion H ((EnvelopingTensorHom.homFunctor E.obj).obj Y.obj)
      change (EnvelopingTensorHom.homEquiv E.obj X'.obj Y.obj).symm ((f.hom ≫ g.hom) ≫ j) =
        (EnvelopingTensorHom.tensorFunctor E.obj).map f.hom ≫
          (EnvelopingTensorHom.homEquiv E.obj X.obj Y.obj).symm (g.hom ≫ j)
      rw [Category.assoc]
      simpa only [EnvelopingTensorHom.adjunction,Adjunction.mkOfHomEquiv_homEquiv] using
        (EnvelopingTensorHom.adjunction E.obj).homEquiv_naturality_left_symm f.hom (g.hom ≫ j)
    homEquiv_naturality_right := by
      intro X Y Y' f g
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rfl }

end BGG.RelativeWeightTensor

attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
