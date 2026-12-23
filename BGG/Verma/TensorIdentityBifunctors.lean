import BGG.Verma.TensorIdentityEnveloping
import BGG.Enveloping.TensorEquiv
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Products.Basic

/-! Both sides of the tensor identity as bifunctors on actual enveloping modules. -/
noncomputable section
namespace BGG.TensorIdentity
open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
universe u
variable {K B L : Type u} [Field K] [LieRing B] [LieAlgebra K B] [LieRing L] [LieAlgebra K L]
  (g : B →ₗ⁅K⁆ L)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "R" => UniversalEnvelopingAlgebra K B


local notation "φ" => PBW.envelopingMap g
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- First restrict the left module and form the diagonal tensor, then induce. -/
def inducedTensor (X : (ModuleCat.{u} U × ModuleCat.{u} R)) : ModuleCat.{u} U := by
  letI := restrictedModule (E := X.1) g
  letI := restrictedTower (E := X.1) g
  letI := restrictedComm (E := X.1) g
  letI := tensorEnvelopingModule (K := K) (L := B) (M := X.1) (N := X.2)
  exact ModuleCat.of U (Induction.Space (V := X.1 ⊗[K] X.2) (φ))

/-- The unit tensors in the inducing space. -/
def unitTensor (X : (ModuleCat.{u} U × ModuleCat.{u} R)) (z : X.1 ⊗[K] X.2) : inducedTensor g X := by
  letI := restrictedModule (E := X.1) g
  letI := restrictedTower (E := X.1) g
  letI := restrictedComm (E := X.1) g
  letI := tensorEnvelopingModule (K := K) (L := B) (M := X.1) (N := X.2)
  exact Induction.tensor (φ) 1 z

/-- Enveloping-linear maps on the induced tensor agree if they agree on pure unit tensors. -/
theorem inducedTensor_ext {X : (ModuleCat.{u} U × ModuleCat.{u} R)} {Y : ModuleCat.{u} U} {p q : inducedTensor g X ⟶ Y}
    (h : ∀ x : X.1, ∀ v : X.2,
      p.hom (unitTensor g X (x ⊗ₜ[K] v)) = q.hom (unitTensor g X (x ⊗ₜ[K] v))) : p = q := by
  let := restrictedModule (E := X.1) g
  let := restrictedTower (E := X.1) g
  let := restrictedComm (E := X.1) g
  let := tensorEnvelopingModule (K := K) (L := B) (M := X.1) (N := X.2)
  let := tensorEnvelopingModule_isScalarTower (K := K) (L := B) (M := X.1) (N := X.2)
  apply ModuleCat.hom_ext
  apply Induction.hom_ext (f := φ) (V := X.1 ⊗[K] X.2)
  intro z
  change p.hom (Induction.unit (φ) z) = q.hom (Induction.unit (φ) z)
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,p.hom.map_add,q.hom.map_add,ha,hb]
  | tmul x v => exact h x v

/-- Simultaneous maps in the two variables on the induced tensor. -/
def inducedTensorMap {X Y : (ModuleCat.{u} U × ModuleCat.{u} R)} (f : X ⟶ Y) : inducedTensor g X ⟶ inducedTensor g Y := by
  letI := restrictedModule (E := X.1) g
  letI := restrictedTower (E := X.1) g
  letI := restrictedComm (E := X.1) g
  letI := restrictedModule (E := Y.1) g
  letI := restrictedTower (E := Y.1) g
  letI := restrictedComm (E := Y.1) g
  letI := tensorEnvelopingModule (K := K) (L := B) (M := X.1) (N := X.2)
  letI := tensorEnvelopingModule_isScalarTower (K := K) (L := B) (M := X.1) (N := X.2)
  letI := tensorEnvelopingModule (K := K) (L := B) (M := Y.1) (N := Y.2)
  letI := tensorEnvelopingModule_isScalarTower (K := K) (L := B) (M := Y.1) (N := Y.2)
  let a : X.1 →ₗ[R] Y.1 :=
    { toFun := f.1.hom
      map_add' := f.1.hom.map_add
      map_smul' := fun b x => f.1.hom.map_smul ((φ) b) x }
  exact ModuleCat.ofHom (Induction.map (φ) (tensorEnvelopingMap a f.2.hom))

theorem inducedTensorMap_unit {X Y : (ModuleCat.{u} U × ModuleCat.{u} R)} (f : X ⟶ Y) (x : X.1) (v : X.2) :
    (inducedTensorMap g f).hom (unitTensor g X (x ⊗ₜ[K] v)) =
      unitTensor g Y (f.1.hom x ⊗ₜ[K] f.2.hom v) := rfl

/-- The first bifunctor is induction of the restricted tensor. -/
def induceTensorFunctor : (ModuleCat.{u} U × ModuleCat.{u} R) ⥤ ModuleCat.{u} U where
  obj := inducedTensor g
  map := inducedTensorMap g
  map_id X := by apply inducedTensor_ext g; intro x v; rfl
  map_comp f h := by apply inducedTensor_ext g; intro x v; rfl

/-- First induce the second argument and then tensor with the first. -/
def tensorInduced (X : (ModuleCat.{u} U × ModuleCat.{u} R)) : ModuleCat.{u} U := by
  letI := tensorEnvelopingModule (K := K) (L := L) (M := X.1)
    (N := Induction.Space (V := X.2) (φ))
  exact ModuleCat.of U (X.1 ⊗[K] Induction.Space (V := X.2) (φ))

/-- The second bifunctor applies the ordinary tensor map to the given left map
and the induced right map. -/
def tensorInduceFunctor : (ModuleCat.{u} U × ModuleCat.{u} R) ⥤ ModuleCat.{u} U where
  obj := tensorInduced g
  map {X Y} f := ModuleCat.ofHom (X := tensorInduced g X) (Y := tensorInduced g Y)
    (tensorEnvelopingMap f.1.hom (Induction.map (φ) f.2.hom))
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change tensorEnvelopingMap (LinearMap.id («R» := U) (M := X.1))
      (Induction.map (φ) (LinearMap.id («R» := R) (M := X.2))) z = z
    rw [Induction.map_id]
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,hx,hy]
    | tmul x y => rfl
  map_comp {X Y Z} f h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change tensorEnvelopingMap (h.1.hom.comp f.1.hom)
        (Induction.map (φ) (h.2.hom.comp f.2.hom)) z =
      tensorEnvelopingMap h.1.hom (Induction.map (φ) h.2.hom)
        (tensorEnvelopingMap f.1.hom (Induction.map (φ) f.2.hom) z)
    rw [Induction.map_comp]
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul x y => rfl

end BGG.TensorIdentity
