import BGG.Enveloping.TensorCohomology
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-! Diagonal tensoring carries actual enveloping projective resolutions to projective resolutions. -/

noncomputable section

namespace BGG.EnvelopingTensorResolution

open CategoryTheory CategoryTheory.Limits CEAugmentation
open scoped ModuleCat.Algebra TensorProduct

universe u

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L]
variable (E : Type u) [AddCommGroup E] [Module K E]
  [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]

local notation "U" => UniversalEnvelopingAlgebra K L
attribute [local instance] EnvelopingTensorHom.tensorAdditive EnvelopingTensorHom.tensorLeftAdjoint
  EnvelopingTensorHom.tensorPreservesFiniteLimits
  EnvelopingTensorHom.homPreservesFiniteColimits

/-- Diagonal tensoring preserves projectivity via its right adjoint, which preserves epimorphisms. -/
theorem tensor_projective (X : ModuleCat.{u} U) (hX : Projective X) :
    Projective ((EnvelopingTensorHom.tensorFunctor E).obj X) :=
  (EnvelopingTensorHom.adjunction E).map_projective X hX

set_option backward.isDefEq.respectTransparency false in
/-- Map a projective resolution by the exact tensor functor and identify its endpoint. -/
def mapResolution {X Y : ModuleCat.{u} U} (R : ProjectiveResolution X)
    (e : (EnvelopingTensorHom.tensorFunctor E).obj X ≅ Y) : ProjectiveResolution Y := by
  let F := EnvelopingTensorHom.tensorFunctor (K := K) (L := L) E
  let s := ChainComplex.single₀ (ModuleCat.{u} U)
  let fc := F.mapHomologicalComplex (ComplexShape.down ℕ)
  let i := HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0
  let π : fc.obj R.complex ⟶ s.obj Y := fc.map R.π ≫ i.hom.app X ≫ s.map e.hom
  exact
    { complex := fc.obj R.complex
      projective := fun n => tensor_projective E (R.complex.X n) (R.projective n)
      π := π
      quasiIso := by dsimp only [π]; infer_instance }

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero augmentation is the mapped augmentation followed by the endpoint isomorphism. -/
theorem mapResolution_π_zero {X Y : ModuleCat.{u} U} (R : ProjectiveResolution X)
    (e : (EnvelopingTensorHom.tensorFunctor E).obj X ≅ Y) :
    (mapResolution E R e).π.f 0 = (EnvelopingTensorHom.tensorFunctor E).map (R.π.f 0) ≫ e.hom := by
  simp [mapResolution, HomologicalComplex.singleMapHomologicalComplex] <;> rfl

section CE

variable [NeZero (2 : K)]
attribute [local instance] freeTrivialModule

/-- Tensor the free Chevalley–Eilenberg resolution of the trivial module with a coefficient module. -/
def ceResolution {m : ℕ} (b : Module.Basis (Fin m) K L) :
    ProjectiveResolution (ModuleCat.of U E) :=
  mapResolution E (freeProjectiveResolution b) (EnvelopingTensorCohomology.tensorTrivialIso E)

end CE

end BGG.EnvelopingTensorResolution
