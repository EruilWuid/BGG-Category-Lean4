import BGG.Lie.CEAugmentation
import BGG.Lie.CEBracketBoundary

/-! The free left enveloping-algebra boundary in degree two. -/
noncomputable section
namespace BGG.CEAugmentation
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
local notation "U" => UniversalEnvelopingAlgebra R L
local notation "ι" => (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ U)

/-- The two multiplication terms of the free boundary, on a wedge of two generators. -/
def freeActionAlt : AlternatingMap R L (U ⊗[R] L) (Fin 2) where
  toFun v := ι (v 0) ⊗ₜ[R] v 1 - ι (v 1) ⊗ₜ[R] v 0
  map_update_add' v i x y := by
    fin_cases i <;> simp [Function.update, TensorProduct.add_tmul, TensorProduct.tmul_add] <;> abel
  map_update_smul' v i c x := by
    fin_cases i <;> simp [Function.update, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]
  map_eq_zero_of_eq' v i j h hij := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- The free formula at coefficient one, descended to the exterior square. -/
def freeWedgeBoundary : (⋀[R]^2 L) →ₗ[R] U ⊗[R] L :=
  exteriorPower.alternatingMapLinearEquiv freeActionAlt -
    (TensorProduct.mk R U L 1).comp CEBracketBoundary.wedgeBracket

/-- Extension by left multiplication on the free coefficient. -/
def freeBoundaryTwo : (U ⊗[R] (⋀[R]^2 L)) →ₗ[U] U ⊗[R] L :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton U _ (freeWedgeBoundary (R := R) (L := L)))

theorem freeBoundaryTwo_tmul_wedge (u : U) (v : Fin 2 → L) :
    freeBoundaryTwo (u ⊗ₜ[R] exteriorPower.ιMulti R 2 v) =
      (u * ι (v 0)) ⊗ₜ[R] v 1 - (u * ι (v 1)) ⊗ₜ[R] v 0 - u ⊗ₜ[R] ⁅v 0, v 1⁆ := by
  change u • (freeWedgeBoundary (exteriorPower.ιMulti R 2 v)) = _
  simp only [freeWedgeBoundary, LinearMap.sub_apply, LinearMap.comp_apply,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, CEBracketBoundary.wedgeBracket_wedge]
  change u • (ι (v 0) ⊗ₜ[R] v 1 - ι (v 1) ⊗ₜ[R] v 0 - (1 : U) ⊗ₜ[R] ⁅v 0, v 1⁆) = _
  simp only [smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem freeBoundaryOne_comp_freeBoundaryTwo :
    (freeBoundaryOne (R := R) (L := L)).comp freeBoundaryTwo = 0 := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro u z
  let f := (((freeBoundaryOne (R := R) (L := L)).comp freeBoundaryTwo).restrictScalars R).comp
    (TensorProduct.mk R U (⋀[R]^2 L) u)
  have hf : f = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change freeBoundaryOne (freeBoundaryTwo (u ⊗ₜ[R] exteriorPower.ιMulti R 2 v)) = 0
    rw [freeBoundaryTwo_tmul_wedge]
    simp only [map_sub, freeBoundaryOne_tmul, mul_assoc]
    have h := (UniversalEnvelopingAlgebra.ι R).map_lie (v 0) (v 1)
    change ι ⁅v 0, v 1⁆ = ι (v 0) * ι (v 1) - ι (v 1) * ι (v 0) at h
    rw [h, mul_sub, sub_self]
  exact DFunLike.congr_fun hf z

end BGG.CEAugmentation
