import BGG.CategoryO.RelativeBorelLineHom

/-! Exact Cartan-weight restriction between the ambient and Borel weight categories. -/

noncomputable section

namespace BGG.RelativeBorel

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "W" => RelativeWeightModules.Category K L H
local notation "Wᵇ" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)
local notation "J" => RelativeWeightModules.inclusion K L H
local notation "Jᵇ" => RelativeWeightModules.inclusion K (bPos H Δ) (cartan H Δ)
local notation "O" => CategoryO K L H (nPos H Δ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

/-- The inclusion of native category O into all ambient Cartan-weight modules. -/
abbrev ambientFromO : O ⥤ W := RelativeWeightModules.fromCategoryO K L H (nPos H Δ)

instance ambientFromO_additive : (ambientFromO H Δ).Additive where
  map_add := rfl

instance ambientFromO_linear : Functor.Linear K (ambientFromO H Δ) where
  map_smul _ _ := rfl

instance ambientFromO_preservesFiniteLimits : PreservesFiniteLimits (ambientFromO H Δ) := by
  letI : PreservesFiniteLimits ((ambientFromO H Δ) ⋙ J) :=
    inferInstanceAs (PreservesFiniteLimits (categoryOInclusion K L H (nPos H Δ)))
  exact preservesFiniteLimits_of_reflects_of_preserves (ambientFromO H Δ) (J)

instance ambientFromO_preservesFiniteColimits : PreservesFiniteColimits (ambientFromO H Δ) := by
  letI : PreservesFiniteColimits ((ambientFromO H Δ) ⋙ J) :=
    inferInstanceAs (PreservesFiniteColimits (categoryOInclusion K L H (nPos H Δ)))
  exact preservesFiniteColimits_of_reflects_of_preserves (ambientFromO H Δ) (J)

/-- The actual restriction of an arbitrary ambient Cartan-weight module to the Borel. -/
def relativeRestriction : W ⥤ Wᵇ :=
  (RelativeWeightModules.property K (bPos H Δ) (cartan H Δ)).lift
    ((J) ⋙ restriction H Δ) (fun X => restriction_property H Δ X.obj X.property)

instance relativeRestriction_additive : (relativeRestriction H Δ).Additive where
  map_add := rfl

instance relativeRestriction_linear : Functor.Linear K (relativeRestriction H Δ) where
  map_smul f r := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    ext x
    change (algebraMap K (UniversalEnvelopingAlgebra K L) r) • f.hom.hom x =
      (PBW.envelopingMap (bPos H Δ).incl (algebraMap K (UniversalEnvelopingAlgebra K (bPos H Δ)) r)) •
        f.hom.hom x
    rw [AlgHom.commutes]

instance relativeRestriction_preservesFiniteLimits : PreservesFiniteLimits (relativeRestriction H Δ) := by
  letI : PreservesFiniteLimits (restriction H Δ) := (restriction_exact H Δ).1
  letI : PreservesFiniteLimits ((relativeRestriction H Δ) ⋙ (Jᵇ)) :=
    inferInstanceAs (PreservesFiniteLimits ((J) ⋙ restriction H Δ))
  exact preservesFiniteLimits_of_reflects_of_preserves (relativeRestriction H Δ) (Jᵇ)

instance relativeRestriction_preservesFiniteColimits : PreservesFiniteColimits (relativeRestriction H Δ) := by
  letI : PreservesFiniteColimits (restriction H Δ) := (restriction_exact H Δ).2
  letI : PreservesFiniteColimits ((relativeRestriction H Δ) ⋙ (Jᵇ)) :=
    inferInstanceAs (PreservesFiniteColimits ((J) ⋙ restriction H Δ))
  exact preservesFiniteColimits_of_reflects_of_preserves (relativeRestriction H Δ) (Jᵇ)

/-- This restriction agrees with the original Borel restriction on native category O. -/
theorem ambientFromO_comp_relativeRestriction :
    ambientFromO H Δ ⋙ relativeRestriction H Δ = fromO H Δ := rfl

end BGG.RelativeBorel

