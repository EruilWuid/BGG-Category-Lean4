import BGG.CategoryO.StandardFiltrationHomExact
import BGG.CategoryO.StandardFiltrationSummandWeights
import Mathlib.CategoryTheory.Abelian.ShortExact

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG.StandardFiltration
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true
attribute [local reducible] NativeVermaExtensions.vermaObj
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)

/-- The proved delta formula on the actual native category-O Hom space. -/
theorem native_verma_dualVerma_finrank (μ ν : H →ₗ[K] K) :
    Module.finrank K (NativeVermaExtensions.vermaObj H Δ μ ⟶
      HighestWeightDuality.dualVermaObj H Δ τ hτ ν) =
      @ite ℕ (μ = ν) (Classical.propDecidable _) 1 0 := by
  let X := NativeVermaExtensions.vermaObj H Δ μ
  let Y := HighestWeightDuality.dualVermaObj H Δ τ hτ ν
  refine (InducedCategory.homLinearEquiv (R:=K) (X:=X) (Y:=Y)).finrank_eq.trans ?_
  refine (ModuleCat.homLinearEquiv (S:=K) (M:=X.obj) (N:=Y.obj)).finrank_eq.trans ?_
  letI := Verma.lieRingModule H Δ ν
  letI := Verma.lieModule H Δ ν
  letI := τ.dualLieRingModule (M:=Verma.Space H Δ ν)
  letI := τ.dualLieModule (M:=Verma.Space H Δ ν)
  let W := τ.weightDualSubmodule (M:=Verma.Space H Δ ν) H (adjoint_weightSemisimple H)
  letI := τ.weightDualEnvelopingModule (M:=Verma.Space H Δ ν) H (adjoint_weightSemisimple H)
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L W)
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L W)).symm
  let e : (X.obj →ₗ[UniversalEnvelopingAlgebra K L] Y.obj) ≃ₗ[K] (Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] W) := {
    toFun := fun f => {
      toFun := f
      map_add' := fun x y => f.map_add x y
      map_smul' := fun r x => f.map_smul r x }
    invFun := fun f => {
      toFun := f
      map_add' := fun x y => f.map_add x y
      map_smul' := fun r x => f.map_smul r x }
    left_inv := fun f => by rfl
    right_inv := fun f => by rfl
    map_add' := fun f g => by rfl
    map_smul' := fun c f => by
      apply LinearMap.ext
      intro x
      let w : W := f x
      change (algebraMap K (UniversalEnvelopingAlgebra K L) c) • w = c • w
      exact algebraMap_smul (UniversalEnvelopingAlgebra K L) c w }
  exact e.finrank_eq.trans (Verma.finrank_hom_dualVerma H Δ τ hτ μ ν)
end BGG.StandardFiltration








