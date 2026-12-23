import BGG.Lie.CEFreeCohomology
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-! Ordinary Lie algebra cohomology of actual coinduced coefficient modules. -/

noncomputable section

namespace BGG.CECoinduced

open CategoryTheory CategoryTheory.Abelian
open CEAugmentation CEFreeCohomology
open scoped ModuleCat.Algebra

universe u

variable {K : Type u} [Field K]

/-- A linear map into a field vector space extends across every monomorphism. -/
theorem field_injective (V : ModuleCat.{u} K) : Injective V where
  factors := by
    intro X Y g f hf
    have hi : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp hf
    obtain ⟨r,hr⟩ := f.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    refine ⟨ModuleCat.ofHom (g.hom.comp r),?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change g.hom (r (f.hom x)) = g.hom x
    exact congrArg g.hom (LinearMap.congr_fun hr x)

variable (L : Type u) [LieRing L] [LieAlgebra K L]

local notation "U" => UniversalEnvelopingAlgebra K L

/-- The actual coinduced enveloping module obtained from a field vector space. -/
def coefficient (V : ModuleCat.{u} K) : ModuleCat.{u} U :=
  (ModuleCat.coextendScalars (algebraMap K U)).obj V

/-- Coinduction along the scalar inclusion yields an injective enveloping module. -/
theorem coefficient_injective (V : ModuleCat.{u} K) : Injective (coefficient L V) :=
  (ModuleCat.restrictCoextendScalarsAdj (algebraMap K U)).map_injective V (field_injective V)

variable [NeZero (2 : K)] [Module.Finite K L]

attribute [local instance] CEAugmentation.freeTrivialModule
local instance envelopingHasExt : HasExt.{u} (ModuleCat.{u} U) :=
  hasExt_of_enoughProjectives.{u} _

/-- Positive-degree ordinary cohomology of coinduced coefficients vanishes. -/
theorem cohomology_subsingleton (V : ModuleCat.{u} K) (n : ℕ) :
    Subsingleton (Cohomology (K := K) (L := L) (M := coefficient L V) (n+1)) := by
  let E := coefficient L V
  letI : Injective E := coefficient_injective L V
  letI : Subsingleton (Ext (ModuleCat.of U K) E (n+1)) :=
    Ext.subsingleton_of_injective (ModuleCat.of U K) E n
  exact (extEquiv (Module.finBasis K L) (M := E) (n+1)).injective.subsingleton

/-- Every positive-degree closed cochain has an actual primitive. -/
theorem exists_primitive (V : ModuleCat.{u} K) (n : ℕ)
    (f : (⋀[K]^(n+1) L) →ₗ[K] coefficient L V)
    (hf : coboundary (K := K) (L := L) (M := coefficient L V) (n+1) f = 0) :
    ∃ g : (⋀[K]^n L) →ₗ[K] coefficient L V, coboundary n g = f := by
  let c : cocycles (K := K) (L := L) (M := coefficient L V) (n+1) := ⟨f,hf⟩
  let B := boundaries (K := K) (L := L) (M := coefficient L V) (n+1)
  letI := cohomology_subsingleton L V n
  have hc : B.mkQ c = 0 := Subsingleton.elim _ _
  obtain ⟨g,hg⟩ := (show c ∈ LinearMap.range (intoCocycles n) from
    (Submodule.Quotient.mk_eq_zero B).mp hc)
  exact ⟨g,congrArg Subtype.val hg⟩

end BGG.CECoinduced