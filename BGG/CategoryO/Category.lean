import BGG.CategoryO.Closure
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Category O as a full subcategory of enveloping algebra modules

This wrapper fixes the scalar restriction along `algebraMap k U(g)` explicitly.
It supplies the category and its fully faithful inclusion only; it asserts
neither abelianness nor finite length.
-/
namespace BGG
open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable (k : Type u) (g : Type v) [Field k] [LieRing g] [LieAlgebra k g]
variable (H N : LieSubalgebra k g)

/-- Membership for a bundled U(g)-module, using its canonical k-action. -/
def categoryOProperty : ObjectProperty (ModuleCat.{w} (UniversalEnvelopingAlgebra k g)) :=
  fun M => by
    letI := Module.compHom M (algebraMap k (UniversalEnvelopingAlgebra k g))
    letI : IsScalarTower k (UniversalEnvelopingAlgebra k g) M :=
      IsScalarTower.of_compHom k (UniversalEnvelopingAlgebra k g) M
    letI : SMulCommClass (UniversalEnvelopingAlgebra k g) k M :=
      ⟨fun a c m => by
        change a • (algebraMap k (UniversalEnvelopingAlgebra k g) c • m) =
          algebraMap k (UniversalEnvelopingAlgebra k g) c • (a • m)
        rw [smul_smul, smul_smul, Algebra.commutes c a]⟩
    exact IsInCategoryO k g H N M

/-- The full subcategory cut out by the three category O conditions. -/
abbrev CategoryO := (categoryOProperty.{u,v,w} k g H N).FullSubcategory

/-- The inclusion keeps the underlying module and every U(g)-linear morphism. -/
def categoryOInclusion : CategoryO.{u,v,w} k g H N ⥤
    ModuleCat.{w} (UniversalEnvelopingAlgebra k g) :=
  (categoryOProperty k g H N).ι

instance : (categoryOInclusion.{u,v,w} k g H N).Full :=
  inferInstanceAs ((categoryOProperty k g H N).ι.Full)

instance : (categoryOInclusion.{u,v,w} k g H N).Faithful :=
  inferInstanceAs ((categoryOProperty k g H N).ι.Faithful)

end BGG

