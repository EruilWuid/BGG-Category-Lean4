import BGG.Verma.TensorIdentityBifunctors

/-! Naturality of the tensor identity in the two modules simultaneously (§3.6). -/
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

/-- The established enveloping-linear tensor identity gives the component at each pair. -/
def tensorIdentityIso (X : ModuleCat.{u} U × ModuleCat.{u} R) :
    inducedTensor g X ≅ tensorInduced g X := by
  letI := restrictedModule (E := X.1) g
  letI := restrictedTower (E := X.1) g
  letI := restrictedComm (E := X.1) g
  letI := tensorEnvelopingModule (K := K) (L := B) (M := X.1) (N := X.2)
  letI := tensorEnvelopingModule (K := K) (L := L) (M := X.1)
    (N := Induction.Space (V := X.2) (φ))
  exact (equivOfEnveloping (E := X.1) (V := X.2) g).toModuleIso

/-- The component carries the unit tensor of x and v to x tensored with the induced unit of v. -/
theorem tensorIdentityIso_unit (X : ModuleCat.{u} U × ModuleCat.{u} R) (x : X.1) (v : X.2) :
    (tensorIdentityIso g X).hom.hom (unitTensor g X (x ⊗ₜ[K] v)) =
      (show tensorInduced g X from x ⊗ₜ[K] Induction.tensor (φ) 1 v) :=
  equivOfEnveloping_generator g x v

/-- The naturality square commutes for every pair of module homomorphisms. -/
theorem tensorIdentityIso_natural {X Y : ModuleCat.{u} U × ModuleCat.{u} R} (f : X ⟶ Y) :
    (induceTensorFunctor g).map f ≫ (tensorIdentityIso g Y).hom =
      (tensorIdentityIso g X).hom ≫ (tensorInduceFunctor g).map f := by
  apply inducedTensor_ext g (X := X)
  intro x v
  change (tensorIdentityIso g Y).hom.hom
      ((inducedTensorMap g f).hom (unitTensor g X (x ⊗ₜ[K] v))) =
    ((tensorInduceFunctor g).map f).hom ((tensorIdentityIso g X).hom.hom (unitTensor g X (x ⊗ₜ[K] v)))
  rw [inducedTensorMap_unit,tensorIdentityIso_unit,tensorIdentityIso_unit]
  rfl

/-- The tensor identity is an isomorphism of bifunctors, with no finiteness
assumption on either module and no injectivity assumption on the Lie map. -/
def tensorIdentityNatIso : induceTensorFunctor g ≅ tensorInduceFunctor g :=
  NatIso.ofComponents (tensorIdentityIso g) (fun f => tensorIdentityIso_natural g f)

end BGG.TensorIdentity
