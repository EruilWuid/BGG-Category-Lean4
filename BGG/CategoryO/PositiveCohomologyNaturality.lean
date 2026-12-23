import BGG.CategoryO.VermaExtPositiveCohomology
import BGG.Lie.CartanRelativeNaturality

/-! Actual maps on the Cartan-equivariant positive nilradical cohomology. -/

noncomputable section

namespace BGG.VermaExtPositiveCohomology

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open RelativeBorel RelativeBorelCECartan RelativeBorelPositiveCochains
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule
attribute [local instance] RelativeBorelCECartan.relativeExteriorRing RelativeBorelCECartan.relativeExteriorLie
attribute [local instance] RelativeBorelCECartan.coefficientRing RelativeBorelCECartan.coefficientLie

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

private abbrev RelativeCategoryHere := RelativeWeightModules.Category.{u,u,u} K (bPos H Δ) (cartan H Δ)
local notation "W" => RelativeCategoryHere H Δ
local notation "Hᵇ" => cartan H Δ
local notation "P" => RelativeBorelDual.positiveRestriction H Δ
local notation "D[" n "," X "]" => coboundaryLie H Δ n X
local notation "Z[" n "," X "]" => LieModuleHom.ker (coboundaryLie H Δ n X)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

/-- The underlying coefficient map is still equivariant for the original Cartan action. -/
def positiveCoefficientMap {X Y : W} (f : X ⟶ Y) : (P).obj X.obj →ₗ⁅K,Hᵇ⁆ (P).obj Y.obj where
  toLinearMap := (((P).map f.hom).hom).restrictScalars K
  map_lie' := by
    intro a x
    let u := UniversalEnvelopingAlgebra.ι K (a:bPos H Δ)
    let k : X.obj →ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)] Y.obj := f.hom.hom
    let y : X.obj := x
    exact k.map_smul u y

/-- Postcomposition gives the induced cochain map with the actual adjoint Cartan action. -/
def positiveCochainMap {X Y : W} (f : X ⟶ Y) (n : ℕ) : Cochains H Δ n X →ₗ⁅K,Hᵇ⁆ Cochains H Δ n Y where
  toLinearMap := (positiveCoefficientMap H Δ f).toLinearMap.compRight K
  map_lie' := by
    intro a c
    apply LinearMap.ext
    intro v
    change positiveCoefficientMap H Δ f ((⁅a,c⁆ : Cochains H Δ n X) v) =
      (⁅a,(positiveCoefficientMap H Δ f).toLinearMap.comp c⁆ : Cochains H Δ n Y) v
    rw [LieHom.lie_apply,LieHom.lie_apply,map_sub]
    change positiveCoefficientMap H Δ f ⁅a,c v⁆ - positiveCoefficientMap H Δ f (c ⁅a,v⁆) =
      ⁅a,positiveCoefficientMap H Δ f (c v)⁆ - positiveCoefficientMap H Δ f (c ⁅a,v⁆)
    rw [(positiveCoefficientMap H Δ f).map_lie]

theorem positiveCochainMap_coboundary {X Y : W} (f : X ⟶ Y) (n : ℕ) (c : Cochains H Δ n X) :
    D[n,Y] (positiveCochainMap H Δ f n c) = positiveCochainMap H Δ f (n+1) (D[n,X] c) :=
  CEFreeCochains.coboundary_postcomp n ((P).map f.hom).hom c

/-- Restrict the induced cochain map to closed cochains. -/
def positiveCyclesMap {X Y : W} (f : X ⟶ Y) (n : ℕ) : Z[n,X] →ₗ⁅K,Hᵇ⁆ Z[n,Y] where
  toLinearMap := (((positiveCochainMap H Δ f n).toLinearMap).comp (Z[n,X]).toSubmodule.subtype).codRestrict
    (Z[n,Y]).toSubmodule (fun c => by
      change D[n,Y] (positiveCochainMap H Δ f n c.val) = 0
      rw [positiveCochainMap_coboundary,show D[n,X] c.val = 0 from c.property,map_zero])
  map_lie' := fun {a c} => Subtype.ext ((positiveCochainMap H Δ f n).map_lie a c.val)

theorem positiveCyclesMap_boundaries {X Y : W} (f : X ⟶ Y) (n : ℕ) {c : Z[n,X]}
    (hc : c ∈ boundaries H Δ X n) :
    positiveCyclesMap H Δ f n c ∈ boundaries H Δ Y n := by
  cases n with
  | zero =>
    have h : c=0 := by simpa [boundaries] using hc
    rw [h,map_zero]
    exact LieSubmodule.zero_mem _
  | succ n =>
    change c ∈ (WeightHomology.intoCycles D[n,X] D[n+1,X] (coboundary_squared H Δ n X)).range at hc
    obtain ⟨a,rfl⟩ := hc
    refine ⟨positiveCochainMap H Δ f n a,?_⟩
    apply Subtype.ext
    exact positiveCochainMap_coboundary H Δ f n a

/-- The induced Cartan morphism on the actual ordinary positive cohomology quotient. -/
def positiveCohomologyMap {X Y : W} (f : X ⟶ Y) (n : ℕ) : Cohomology H Δ n X →ₗ⁅K,Hᵇ⁆ Cohomology H Δ n Y where
  toLinearMap := (boundaries H Δ X n).toSubmodule.mapQ (boundaries H Δ Y n).toSubmodule
    (positiveCyclesMap H Δ f n).toLinearMap (fun _ h => positiveCyclesMap_boundaries H Δ f n h)
  map_lie' := by
    intro a x
    obtain ⟨c,rfl⟩ := LieSubmodule.Quotient.surjective_mk' (boundaries H Δ X n) x
    rw [← (LieSubmodule.Quotient.mk' (boundaries H Δ X n)).map_lie]
    change LieSubmodule.Quotient.mk' (boundaries H Δ Y n) (positiveCyclesMap H Δ f n ⁅a,c⁆) =
      ⁅a,LieSubmodule.Quotient.mk' (boundaries H Δ Y n) (positiveCyclesMap H Δ f n c)⁆
    rw [(positiveCyclesMap H Δ f n).map_lie,(LieSubmodule.Quotient.mk' (boundaries H Δ Y n)).map_lie]

theorem positiveCohomologyMap_mk {X Y : W} (f : X ⟶ Y) (n : ℕ) (c : Z[n,X]) :
    positiveCohomologyMap H Δ f n (LieSubmodule.Quotient.mk' (boundaries H Δ X n) c) =
      LieSubmodule.Quotient.mk' (boundaries H Δ Y n) (positiveCyclesMap H Δ f n c) := rfl

end BGG.VermaExtPositiveCohomology
