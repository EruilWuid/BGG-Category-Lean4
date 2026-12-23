import BGG.Lie.CEBracketBoundary

/-! The degree-two boundary on the exterior tensor chain group. -/
noncomputable section
namespace BGG.CEBracketBoundary
open scoped TensorProduct
variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The signed generator formula as a linear function of the coefficient. -/
def coefficientBoundary (x y : L) : M →ₗ[R] L ⊗[R] M :=
  ((TensorProduct.mk R L M y).comp (LieModule.toEnd R L M x)) -
  ((TensorProduct.mk R L M x).comp (LieModule.toEnd R L M y)) +
  TensorProduct.mk R L M ⁅x, y⁆

@[simp] theorem coefficientBoundary_apply (x y : L) (m : M) :
    coefficientBoundary (R := R) x y m = boundaryTwoGenerator x y m := rfl

/-- Alternation of the complete formula, including both action terms. -/
def boundaryAlt : AlternatingMap R L (M →ₗ[R] L ⊗[R] M) (Fin 2) where
  toFun v := coefficientBoundary (v 0) (v 1)
  map_update_add' v i x y := by
    apply LinearMap.ext
    intro m
    fin_cases i <;> simp [Function.update, boundaryTwoGenerator, add_lie, lie_add,
      TensorProduct.add_tmul, TensorProduct.tmul_add] <;> abel
  map_update_smul' v i c x := by
    apply LinearMap.ext
    intro m
    fin_cases i <;> simp [Function.update, boundaryTwoGenerator, smul_lie, lie_smul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_sub]
  map_eq_zero_of_eq' v i j h hij := by
    apply LinearMap.ext
    intro m
    fin_cases i <;> fin_cases j <;> simp_all [boundaryTwoGenerator]

/-- The differential from exterior degree two to degree one. -/
def boundaryTwo : ((⋀[R]^2 L) ⊗[R] M) →ₗ[R] L ⊗[R] M :=
  TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv boundaryAlt)

@[simp] theorem boundaryTwo_wedge_tmul (v : Fin 2 → L) (m : M) :
    boundaryTwo (exteriorPower.ιMulti R 2 v ⊗ₜ[R] m) =
      boundaryTwoGenerator (v 0) (v 1) m := by
  rw [boundaryTwo, TensorProduct.lift.tmul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- Consecutive boundaries compose to zero on the entire degree-two chain group. -/
theorem boundaryOne_comp_boundaryTwo :
    (LieModule.toModuleHom R L M).toLinearMap.comp boundaryTwo = 0 := by
  apply TensorProduct.ext'
  intro z m
  let insert := (TensorProduct.mk R (⋀[R]^2 L) M).flip m
  let f := ((LieModule.toModuleHom R L M).toLinearMap.comp boundaryTwo).comp insert
  have hf : f = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change LieModule.toModuleHom R L M (boundaryTwo (exteriorPower.ιMulti R 2 v ⊗ₜ[R] m)) = 0
    rw [boundaryTwo_wedge_tmul, boundaryOne_boundaryTwoGenerator]
  exact DFunLike.congr_fun hf z

end BGG.CEBracketBoundary
