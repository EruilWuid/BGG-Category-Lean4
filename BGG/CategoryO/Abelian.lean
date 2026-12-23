import BGG.CategoryO.Category
import BGG.CategoryO.Subobjects
import BGG.Enveloping.Noetherian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-! Category O is an abelian full subcategory, with kernels and cokernels inherited
from enveloping-algebra modules. The Noetherian assumption is supplied separately
by the finite-dimensional PBW theorem. -/
noncomputable section
namespace BGG
open CategoryTheory CategoryTheory.Limits
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable (k : Type u) (g : Type v) [Field k] [LieRing g] [LieAlgebra k g]
variable (H N : LieSubalgebra k g)


local instance scalarModule (M : ModuleCat.{w} (UniversalEnvelopingAlgebra k g)) : Module k M :=
  Module.compHom M (algebraMap k (UniversalEnvelopingAlgebra k g))

local instance scalarTower (M : ModuleCat.{w} (UniversalEnvelopingAlgebra k g)) : IsScalarTower k (UniversalEnvelopingAlgebra k g) M :=
  IsScalarTower.of_compHom k (UniversalEnvelopingAlgebra k g) M

local instance scalarComm (M : ModuleCat.{w} (UniversalEnvelopingAlgebra k g)) : SMulCommClass (UniversalEnvelopingAlgebra k g) k M :=
  ⟨fun a c m => by
    change a • (algebraMap k (UniversalEnvelopingAlgebra k g) c • m) = algebraMap k (UniversalEnvelopingAlgebra k g) c • (a • m)
    rw [smul_smul, smul_smul, Algebra.commutes c a]⟩

/-- The category O predicate is stable under surjective module maps. -/
theorem categoryOProperty_of_surjective {X Y : ModuleCat.{w} (UniversalEnvelopingAlgebra k g)}
    (f : X ⟶ Y) (hf : Function.Surjective f) (hX : categoryOProperty k g H N X) :
    categoryOProperty k g H N Y := by
  change IsInCategoryO k g H N X at hX
  change IsInCategoryO k g H N Y
  exact hX.of_surjective f.hom hf

instance categoryOProperty_closedUnderQuotients :
    (categoryOProperty.{u,v,w} k g H N).IsClosedUnderQuotients where
  prop_of_epi f _ h := categoryOProperty_of_surjective k g H N f
    ((ModuleCat.epi_iff_surjective f).mp inferInstance) h

/-- Binary products preserve the defining representation-theoretic conditions. -/
theorem categoryOProperty_prod (X Y : ModuleCat.{w} (UniversalEnvelopingAlgebra k g))
    (hX : categoryOProperty k g H N X) (hY : categoryOProperty k g H N Y) :
    categoryOProperty k g H N (ModuleCat.of (UniversalEnvelopingAlgebra k g) (X × Y)) := by
  change IsInCategoryO k g H N X at hX
  change IsInCategoryO k g H N Y at hY
  change IsInCategoryO k g H N (X × Y)
  exact hX.prod hY

instance categoryOProperty_containsZero :
    (categoryOProperty.{u,v,w} k g H N).ContainsZero where
  exists_zero := by
    refine ⟨ModuleCat.of (UniversalEnvelopingAlgebra k g) PUnit, ModuleCat.isZero_of_subsingleton _, ?_⟩
    change IsInCategoryO k g H N PUnit
    dsimp [IsInCategoryO]
    exact ⟨inferInstance, Subsingleton.elim _ _, fun _ => inferInstance⟩

instance categoryOProperty_closedUnderBinaryProducts :
    (categoryOProperty.{u,v,w} k g H N).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    refine (categoryOProperty k g H N).prop_of_iso ?_
      (categoryOProperty_prod k g H N _ _
        (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right)))
    exact IsLimit.conePointUniqueUpToIso (ModuleCat.binaryProductLimitCone _ _).isLimit
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit)

instance categoryOProperty_closedUnderFiniteProducts :
    (categoryOProperty.{u,v,w} k g H N).IsClosedUnderFiniteProducts := .mk'

variable [LieRing.IsNilpotent H] [IsNoetherianRing (UniversalEnvelopingAlgebra k g)]

/-- Noetherianity supplies finite generation for every subrepresentation. -/
theorem categoryOProperty_of_injective {X Y : ModuleCat.{w} (UniversalEnvelopingAlgebra k g)}
    (f : X ⟶ Y) (hf : Function.Injective f) (hY : categoryOProperty k g H N Y) :
    categoryOProperty k g H N X := by
  change IsInCategoryO k g H N Y at hY
  change IsInCategoryO k g H N X
  have : Module.Finite (UniversalEnvelopingAlgebra k g) Y := hY.1
  have : IsNoetherian (UniversalEnvelopingAlgebra k g) X := isNoetherian_of_injective f.hom hf
  exact hY.of_injective_of_finite f.hom hf

instance categoryOProperty_closedUnderSubobjects :
    (categoryOProperty.{u,v,w} k g H N).IsClosedUnderSubobjects where
  prop_of_mono f _ h := categoryOProperty_of_injective k g H N f
    ((ModuleCat.mono_iff_injective f).mp inferInstance) h

/-- Category O is abelian, with no abelian-category hypothesis on itself. -/
instance categoryOAbelian : Abelian (CategoryO.{u,v,w} k g H N) := inferInstance

/-- The full inclusion preserves each kernel. -/
instance categoryOInclusion_preservesKernel {X Y : CategoryO.{u,v,w} k g H N} (f : X ⟶ Y) :
    PreservesLimit (parallelPair f 0) (categoryOInclusion k g H N) :=
  (categoryOProperty k g H N).preservesKernels_ι f

/-- The full inclusion preserves each cokernel. -/
instance categoryOInclusion_preservesCokernel {X Y : CategoryO.{u,v,w} k g H N} (f : X ⟶ Y) :
    PreservesColimit (parallelPair f 0) (categoryOInclusion k g H N) :=
  (categoryOProperty k g H N).preservesCokernels_ι f

/-- The inclusion is left exact: all finite limits agree with those of modules. -/
instance categoryOInclusion_preservesFiniteLimits :
    PreservesFiniteLimits (categoryOInclusion.{u,v,w} k g H N) :=
  Functor.preservesFiniteLimits_of_preservesKernels _

/-- The inclusion is right exact as well: all finite colimits agree with modules. -/
instance categoryOInclusion_preservesFiniteColimits :
    PreservesFiniteColimits (categoryOInclusion.{u,v,w} k g H N) :=
  Functor.preservesFiniteColimits_of_preservesCokernels _

end BGG

namespace BGG
open CategoryTheory CategoryTheory.Limits
universe u v w
variable (k : Type u) (g : Type v) [Field k] [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g] (H N : LieSubalgebra k g) [LieRing.IsNilpotent H]

/-- For finite-dimensional g, PBW proves the needed Noetherianity automatically. -/
instance categoryOAbelian_of_finiteDimensional : Abelian (CategoryO.{u,v,w} k g H N) := by
  have := enveloping_isNoetherianRing (K := k) (L := g)
  exact categoryOAbelian k g H N

/-- The actual finite-dimensional category O inclusion is left exact. -/
instance categoryOInclusion_preservesFiniteLimits_of_finiteDimensional :
    PreservesFiniteLimits (categoryOInclusion.{u,v,w} k g H N) := by
  have := enveloping_isNoetherianRing (K := k) (L := g)
  exact categoryOInclusion_preservesFiniteLimits k g H N

/-- The actual finite-dimensional category O inclusion is right exact. -/
instance categoryOInclusion_preservesFiniteColimits_of_finiteDimensional :
    PreservesFiniteColimits (categoryOInclusion.{u,v,w} k g H N) := by
  have := enveloping_isNoetherianRing (K := k) (L := g)
  exact categoryOInclusion_preservesFiniteColimits k g H N

end BGG


