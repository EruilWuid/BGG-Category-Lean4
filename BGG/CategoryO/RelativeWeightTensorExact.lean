import BGG.CategoryO.RelativeWeightTensor
import BGG.CategoryO.RelativeWeightSplitting

/-! Exactness of ambient weight tensor and restricted internal Hom. -/

noncomputable section

namespace BGG.RelativeWeightTensor

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian LieAlgebra.IsKilling RelativeWeightProjective
open scoped ModuleCat.Algebra TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule
attribute [local instance] EnvelopingTensorHom.tensorAdditive EnvelopingTensorHom.tensorPreservesFiniteLimits

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => AmbientWeightCategory H
local notation "J" => RelativeWeightModules.inclusion K L H
local notation "F[" E "]" => tensorFunctor H E
local notation "G[" E "]" => homFunctor H E

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

local instance tensor_isLeftAdjoint (E : W) : (F[E]).IsLeftAdjoint := (adjunction H E).isLeftAdjoint
local instance hom_isRightAdjoint (E : W) : (G[E]).IsRightAdjoint := (adjunction H E).isRightAdjoint
local instance tensor_additive (E : W) : (F[E]).Additive where
  map_add := by
    intro X Y f g
    apply ObjectProperty.hom_ext
    exact (EnvelopingTensorHom.tensorFunctor E.obj).map_add (f := f.hom) (g := g.hom)
local instance hom_additive (E : W) : (G[E]).Additive := (G[E]).additive_of_preserves_binary_products

/-- Tensor is exact because its underlying linear tensor over the ground field is exact. -/
instance tensor_preservesFiniteLimits (E : W) : PreservesFiniteLimits (F[E]) := by
  letI : PreservesFiniteLimits ((F[E]) ⋙ J) :=
    show PreservesFiniteLimits (J ⋙ EnvelopingTensorHom.tensorFunctor E.obj) from inferInstance
  exact preservesFiniteLimits_of_reflects_of_preserves (F[E]) J

/-- A Cartan-linear map postcomposes Cartan-equivariantly for the commutator action. -/
private def cartanPostcompose (E : W) {X Y : W} (s : Y.obj →ₗ⁅K,H⁆ X.obj) :
    (EnvelopingTensorHom.homFunctor E.obj).obj Y.obj →ₗ⁅K,H⁆
      (EnvelopingTensorHom.homFunctor E.obj).obj X.obj := by
  let eY := EnvelopingTensorHom.homScalarEquiv E.obj Y.obj
  let eX := EnvelopingTensorHom.homScalarEquiv E.obj X.obj
  let f := eX.symm.toLinearMap.comp ((s.toLinearMap.compRight K).comp eY.toLinearMap)
  refine { f with map_lie' := ?_ }
  intro h v
  apply eX.injective
  apply LinearMap.ext
  intro x
  change s (eY (UniversalEnvelopingAlgebra.ι K (h:L) • v) x) =
    eX (UniversalEnvelopingAlgebra.ι K (h:L) • f v) x
  rw [EnvelopingTensorHom.homScalarEquiv_iota,EnvelopingTensorHom.homScalarEquiv_iota,map_sub]
  have he (y : E.obj) : eX (f v) y = s (eY v y) := by
    change eX (eX.symm (s.toLinearMap.comp (eY v))) y = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [he,he]
  exact congrArg (fun a : X.obj => a - s (eY v (UniversalEnvelopingAlgebra.ι K (h:L) • x)))
    (s.map_lie h (eY v x))

/-- A Cartan-linear section of a surjection lifts its actual weight-part internal Hom map. -/
theorem homMap_surjective (E : W) {X Y : W} (f : X ⟶ Y) (hf : Function.Surjective f.hom.hom) :
    Function.Surjective ((G[E]).map f).hom.hom := by
  let fH := (envelopingLinearMapToLie f.hom.hom).restrictLie H
  obtain ⟨s,hs⟩ := exists_cartan_section X.property Y.property fH hf
  let t := cartanPostcompose H E s
  intro y
  let x : ((G[E]).obj X).obj := ⟨t y.val,RelativeWeightPart.cartan_map_mem H t y.property⟩
  refine ⟨x,?_⟩
  apply Subtype.ext
  apply (EnvelopingTensorHom.homScalarEquiv E.obj Y.obj).injective
  apply LinearMap.ext
  intro v
  exact hs (EnvelopingTensorHom.homScalarEquiv E.obj Y.obj y.val v)

/-- The weight part of internal Hom preserves cokernels and is exact. -/
instance hom_preservesFiniteColimits (E : W) : PreservesFiniteColimits (G[E]) := by
  apply (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr
  intro S hS
  have hker := ((S.map (G[E])).exact_and_mono_f_iff_f_is_kernel).mpr
    ⟨KernelFork.mapIsLimit _ hS.fIsKernel (G[E])⟩
  apply And.intro hker.1
  apply (J).epi_of_epi_map
  apply (ModuleCat.epi_iff_surjective _).mpr
  have hf : Function.Surjective S.g.hom.hom :=
    (ModuleCat.epi_iff_surjective ((J).map S.g)).mp (by letI := hS.epi_g; infer_instance)
  exact homMap_surjective H E S.g hf

local instance hom_linear (E : W) : (G[E]).Linear K where
  map_smul := by
    intro X Y f r
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    apply Subtype.ext
    apply (EnvelopingTensorHom.homScalarEquiv E.obj Y.obj).injective
    apply LinearMap.ext
    intro v
    let w := (EnvelopingTensorHom.homFunctor E.obj).map f.hom
    let h' := EnvelopingTensorHom.homScalarEquiv E.obj X.obj h.val
    change r • (f.hom.hom (h' v)) =
      EnvelopingTensorHom.homScalarEquiv E.obj Y.obj (r • w.hom h.val) v
    rw [map_smul]
    rfl

local instance ambientHasExt : HasExt.{u+1} W := HasExt.standard _

/-- The restricted tensor–Hom adjunction on actual ambient Ext in every degree. -/
def extEquiv (E X Y : W) (n : ℕ) : Ext.{u+1} ((F[E]).obj X) Y n ≃ₗ[K]
    Ext.{u+1} X ((G[E]).obj Y) n := (adjunction H E).extLinearEquiv K

end BGG.RelativeWeightTensor
