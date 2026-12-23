import BGG.CategoryO.CentralCategory
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Compute a block cokernel after transporting its target by a chosen
isomorphism. This lets us identify the values of shuffling in §7.15. -/
set_option Elab.async false
noncomputable section
namespace BGG.CentralCokernel
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO
open scoped ModuleCat.Algebra
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
variable (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
  {X Y Z : CentralCategory H Δ χ}
local notation "J" => centralCategoryInclusion H Δ χ
set_option backward.isDefEq.respectTransparency false

def underlying (f : X ⟶ Y) :
    (cokernel f).obj ≃ₗ[U] (Y.obj ⧸ f.hom.hom.range) := by
  let : (J).Additive := { map_add := rfl }
  exact ((PreservesCokernel.iso (J) f) ≪≫
    ModuleCat.cokernelIsoRangeQuotient ((J).map f)).toLinearEquiv

def afterIso {N : Type u} [AddCommGroup N] [Module U N] (f : X ⟶ Y) (e : Y ≅ Z)
    (q : Z.obj →ₗ[U] N) (hq : Function.Surjective q)
    (he : (f ≫ e.hom).hom.hom.range = q.ker) :
    (cokernel f).obj ≃ₗ[U] N := by
  let a := cokernel.mapIso f (f ≫ e.hom) (Iso.refl X) e (by simp)
  exact ((J).mapIso a).toLinearEquiv.trans ((underlying H Δ χ (f ≫ e.hom)).trans
    ((Submodule.quotEquivOfEq _ _ he).trans (q.quotKerEquivOfSurjective hq)))

end BGG.CentralCokernel
