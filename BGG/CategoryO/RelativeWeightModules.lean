import BGG.CategoryO.Abelian

/-! The actual category of enveloping modules semisimple over the Cartan subalgebra. -/

noncomputable section

namespace BGG.RelativeWeightModules

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable (K : Type u) (L : Type v) [Field K] [LieRing L] [LieAlgebra K L]
  (H : LieSubalgebra K L) [LieRing.IsNilpotent H]

local notation "U" => UniversalEnvelopingAlgebra K L

local instance envelopingLieRing (X : ModuleCat.{w} U) : LieRingModule L X :=
  lieRingModuleOfEnveloping (k := K) (g := L)

local instance envelopingLieModule (X : ModuleCat.{w} U) : LieModule K L X :=
  lieModuleOfEnveloping (k := K) (g := L)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

/-- The underlying module has an ordinary direct sum of H-weight spaces. -/
def property : ObjectProperty (ModuleCat.{w} U) := fun X => WeightSemisimple K H X

abbrev Category := (property.{u,v,w} K L H).FullSubcategory

/-- The induced category has all actual enveloping-linear morphisms. -/
abbrev inclusion : Category.{u,v,w} K L H ⥤ ModuleCat.{w} U :=
  (property K L H).ι

/-- Every quotient of a weight module inherits the ordinary weight decomposition. -/
instance closedUnderQuotients : (property.{u,v,w} K L H).IsClosedUnderQuotients where
  prop_of_epi f _ h := by
    change WeightSemisimple K H _ at h ⊢
    exact h.of_surjective ((envelopingLinearMapToLie f.hom).restrictLie H)
      ((ModuleCat.epi_iff_surjective f).mp inferInstance)

/-- Every submodule of a weight module inherits the ordinary weight decomposition. -/
instance closedUnderSubobjects : (property.{u,v,w} K L H).IsClosedUnderSubobjects where
  prop_of_mono f _ h := by
    change WeightSemisimple K H _ at h ⊢
    exact h.of_injective ((envelopingLinearMapToLie f.hom).restrictLie H)
      ((ModuleCat.mono_iff_injective f).mp inferInstance)

/-- The zero representation has the required weight decomposition. -/
instance containsZero : (property.{u,v,w} K L H).ContainsZero where
  exists_zero := by
    refine ⟨ModuleCat.of U PUnit, ModuleCat.isZero_of_subsingleton _,?_⟩
    exact Subsingleton.elim _ _

/-- Binary products preserve ordinary weight decompositions. -/
theorem prod_property (X Y : ModuleCat.{w} U) (hX : property K L H X) (hY : property K L H Y) :
    property K L H (ModuleCat.of U (X × Y)) := by
  change WeightSemisimple K H X at hX
  change WeightSemisimple K H Y at hY
  letI := prodLieRingModule (H := H) (M := X) (P := Y)
  letI := prodLieModule (k := K) (H := H) (M := X) (P := Y)
  change WeightSemisimple K H (X × Y)
  exact hX.prod hY

instance closedUnderBinaryProducts : (property.{u,v,w} K L H).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    refine (property K L H).prop_of_iso ?_
      (prod_property K L H _ _ (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right)))
    exact IsLimit.conePointUniqueUpToIso (ModuleCat.binaryProductLimitCone _ _).isLimit
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit)

instance closedUnderFiniteProducts : (property.{u,v,w} K L H).IsClosedUnderFiniteProducts := .mk'

/-- The actual relative weight-module category is abelian. -/
instance abelian : Abelian (Category.{u,v,w} K L H) := inferInstance

instance inclusion_preservesKernel {X Y : Category.{u,v,w} K L H} (f : X ⟶ Y) :
    PreservesLimit (parallelPair f 0) (inclusion K L H) :=
  (property K L H).preservesKernels_ι f

instance inclusion_preservesCokernel {X Y : Category.{u,v,w} K L H} (f : X ⟶ Y) :
    PreservesColimit (parallelPair f 0) (inclusion K L H) :=
  (property K L H).preservesCokernels_ι f

instance inclusion_preservesFiniteLimits : PreservesFiniteLimits (inclusion.{u,v,w} K L H) :=
  Functor.preservesFiniteLimits_of_preservesKernels _

instance inclusion_preservesFiniteColimits : PreservesFiniteColimits (inclusion.{u,v,w} K L H) :=
  Functor.preservesFiniteColimits_of_preservesCokernels _

/-- The inclusion of category O into the relative category uses ordinary weight semisimplicity. -/
def fromCategoryO (N : LieSubalgebra K L) :
    BGG.CategoryO.{u,v,w} K L H N ⥤ Category.{u,v,w} K L H :=
  (property K L H).lift (categoryOInclusion K L H N) (fun X => X.property.2.1)

end BGG.RelativeWeightModules