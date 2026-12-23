import BGG.Lie.CEFreeAction
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Curry

noncomputable section
namespace BGG.CEAugmentation
open scoped TensorProduct
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
local notation "U" => UniversalEnvelopingAlgebra R L

/-- Insert a vector in the first exterior slot. -/
def prependExterior (n : ℕ) : L ⊗[R] (⋀[R]^n L) →ₗ[R] (⋀[R]^(n+1) L) :=
  TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv.toLinearMap.comp
    (exteriorPower.ιMulti R (n+1)).curryLeft)

/-- Sum over oriented pairs. The leading minus gives the free left convention. -/
def freeBracketWedge (n : ℕ) : (⋀[R]^(n+2) L) →ₗ[R] (⋀[R]^(n+1) L) := by
  let sh := (CEBracketBoundary.bracketAlt (R := R) (L := L)).domCoprod (exteriorPower.ιMulti R n)
  let e : Fin 2 ⊕ Fin n ≃ Fin (n+2) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
  exact -exteriorPower.alternatingMapLinearEquiv
    ((prependExterior n).compAlternatingMap (sh.domDomCongr e))

/-- Both terms of the free boundary in each source degree at least two. -/
def freeBoundaryHigher (n : ℕ) :
    (U ⊗[R] (⋀[R]^(n+2) L)) →ₗ[U] U ⊗[R] (⋀[R]^(n+1) L) :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton U _
    (freeActionWedge (n+1) + (TensorProduct.mk R U _ 1).comp (freeBracketWedge n)))

end BGG.CEAugmentation
