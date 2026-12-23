import BGG.Lie.CEFreeDegreeTwo
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

noncomputable section
namespace BGG.CEAugmentation
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
local notation "U" => UniversalEnvelopingAlgebra R L
local notation "ι" => (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ U)

/-- Multiply the distinguished input into the free coefficient. -/
def freeActionSlot (n : ℕ) :
    L →ₗ[R] AlternatingMap R L (U ⊗[R] (⋀[R]^n L)) (Fin n) where
  toFun x := (TensorProduct.mk R U _ (ι x)).compAlternatingMap (exteriorPower.ιMulti R n)
  map_add' x y := by ext v; simp [TensorProduct.add_tmul]
  map_smul' c x := by ext v; simp [TensorProduct.smul_tmul']

/-- Signed omission on the exterior generators. -/
def freeActionWedge (n : ℕ) : (⋀[R]^(n+1) L) →ₗ[R] U ⊗[R] (⋀[R]^n L) :=
  exteriorPower.alternatingMapLinearEquiv
    (AlternatingMap.alternatizeUncurryFin (freeActionSlot n))

theorem freeActionWedge_ιMulti (n : ℕ) (v : Fin (n+1) → L) :
    freeActionWedge n (exteriorPower.ιMulti R (n+1) v) =
      ∑ i : Fin (n+1), (-1 : ℤ) ^ (i : ℕ) •
        (ι (v i) ⊗ₜ[R] exteriorPower.ιMulti R n (i.removeNth v)) := by
  simp [freeActionWedge, AlternatingMap.alternatizeUncurryFin_apply, freeActionSlot]

/-- The action part of the free differential, extended by left multiplication. -/
def freeActionBoundary (n : ℕ) : (U ⊗[R] (⋀[R]^(n+1) L)) →ₗ[U] U ⊗[R] (⋀[R]^n L) :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton U _ (freeActionWedge (R := R) (L := L) n))

end BGG.CEAugmentation

