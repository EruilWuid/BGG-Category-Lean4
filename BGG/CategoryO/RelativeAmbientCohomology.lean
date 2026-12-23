import BGG.CategoryO.CartanRelativeExt
import BGG.CategoryO.RelativeAmbientExt
import BGG.CategoryO.RelativeWeightTensorExact
import BGG.Lie.CartanRelativeWeightCohomology

/-! Humphreys 6.15(a): ambient and category O Ext calculated by relative Lie cohomology. -/

noncomputable section

namespace BGG.CategoryO.RelativeAmbientCohomology

open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
open RelativeWeightProjective RelativeBorel Lie.CartanQuotient
open scoped ModuleCat.Algebra TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => AmbientWeightCategory H
private abbrev CategoryOHere := CategoryO.{u,u,u} K L H (nPos H Δ)
local notation "O" => CategoryOHere H Δ
local notation "J" => ambientFromO H Δ

attribute [local instance] ExtFinite.extFinite_enoughProjectives ExtFinite.extFinite_hasExt
local instance ambientHasExt : HasExt.{u+1} W := HasExt.standard _

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

/-- All scalar-linear maps from the source to the target, with the commutator action. -/
abbrev coefficients (M N : W) : ModuleCat.{u} U := (EnvelopingTensorHom.homFunctor M.obj).obj N.obj

/-- The right tensor unit in the ambient category is the actual trivial representation. -/
def tensorTrivialIso (M : W) : (RelativeWeightTensor.tensorFunctor H M).obj (trivialObject H) ≅ M :=
  ObjectProperty.isoMk _ (EnvelopingTensorCohomology.tensorTrivialIso (K := K) (L := L) M.obj)

/-- Transport the source of ambient Ext along an actual equivariant isomorphism. -/
private def sourceIsoExt {X X' : W} (e : X ≅ X') (N : W) (n : ℕ) :
    Ext.{u+1} X' N n ≃ₗ[K] Ext.{u+1} X N n := by
  let f := (Ext.mk₀ e.hom).precompOfLinear K N (zero_add n)
  let g := (Ext.mk₀ e.inv).precompOfLinear K N (zero_add n)
  have hgf (a : Ext.{u+1} X' N n) : g (f a) = a := by
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp a (zero_add n)) (zero_add n) = a
    simp only [Ext.mk₀_comp_mk₀_assoc,e.inv_hom_id,Ext.mk₀_id_comp]
  have hfg (a : Ext.{u+1} X N n) : f (g a) = a := by
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp a (zero_add n)) (zero_add n) = a
    simp only [Ext.mk₀_comp_mk₀_assoc,e.hom_inv_id,Ext.mk₀_id_comp]
  exact LinearEquiv.ofBijective f ⟨Function.LeftInverse.injective hgf,Function.RightInverse.surjective hfg⟩

/-- The actual relative Ext groups are computed by Cartan-relative Lie cohomology of full internal Hom. -/
def ambientExtEquiv (M N : W) (n : ℕ) : Ext.{u+1} M N n ≃ₗ[K]
    RelativeCohomology (M := coefficients H M N) H Δ n :=
  (sourceIsoExt H (tensorTrivialIso H M) N n).trans
    ((RelativeWeightTensor.extEquiv H M (trivialObject H) N n).trans
      ((trivialExtEquiv H Δ ((RelativeWeightTensor.homFunctor H M).obj N) n).trans
        (weightPartCohomologyEquiv H Δ (coefficients H M N) n)))

/-- Humphreys 6.15(a) for arbitrary category O objects and all extension degrees. -/
def nativeExtEquiv (M N : O) (n : ℕ) : Ext.{u} M N n ≃ₗ[K]
    RelativeCohomology (M := coefficients H ((J).obj M) ((J).obj N)) H Δ n :=
  (RelativeAmbientExt.extEquiv H Δ M N n).trans (ambientExtEquiv H Δ ((J).obj M) ((J).obj N) n)

end BGG.CategoryO.RelativeAmbientCohomology
