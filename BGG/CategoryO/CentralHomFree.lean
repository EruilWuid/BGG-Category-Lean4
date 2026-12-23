import BGG.CategoryO.CentralAlgebra
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Equiv.Opposite

/-! Finite free modules are represented by finite sums of the chosen object. -/
noncomputable section
namespace BGG.CategoryO
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
local instance : HasFiniteBiproducts (CentralCategory H Δ χ) :=
  Abelian.hasFiniteBiproducts (C:=CentralCategory H Δ χ)
set_option allowUnsafeReducibility true
attribute [local reducible] centralHomFunctor

theorem centralEndAlgebra_op_isNoetherian (P : CentralCategory H Δ χ) :
    IsNoetherianRing (End P)ᵐᵒᵖ := by
  letI := centralEndAlgebra_finite H Δ χ P
  letI : Module.Finite K (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  exact IsNoetherianRing.of_finite K (End P)ᵐᵒᵖ

/-- Every finite-dimensional module in the intended target has a finite free presentation. -/
theorem centralFiniteModule_finitelyPresented (P : CentralCategory H Δ χ)
    (M : ModuleCat.{u} (End P)ᵐᵒᵖ)
    (hM : letI : Module K M := Module.compHom M (algebraMap K (End P)ᵐᵒᵖ)
      Module.Finite K M) : Module.FinitePresentation (End P)ᵐᵒᵖ M := by
  letI : Module K M := Module.compHom M (algebraMap K (End P)ᵐᵒᵖ)
  letI : IsScalarTower K (End P)ᵐᵒᵖ M := IsScalarTower.of_compHom K (End P)ᵐᵒᵖ M
  letI : Module.Finite K M := hM
  letI := centralEndAlgebra_op_isNoetherian H Δ χ P
  letI := Module.Finite.of_restrictScalars_finite K (End P)ᵐᵒᵖ M
  exact Module.finitePresentation_of_finite _ _

/-- The actual Hom representation of n copies is the free End(P)-right module of rank n. -/
def centralHomFreeEquiv (P : CentralCategory H Δ χ) (n : ℕ) :
    (P ⟶ (⨁ fun _ : Fin n => P)) ≃ₗ[(End P)ᵐᵒᵖ]
      (Fin n → (End P)ᵐᵒᵖ) where
  toFun t i := MulOpposite.op (t ≫ biproduct.π (fun _ : Fin n => P) i)
  invFun v := ∑ i : Fin n, (MulOpposite.unop (v i)) ≫ biproduct.ι (fun _ : Fin n => P) i
  map_add' t s := by
    funext i
    simp only [Preadditive.add_comp, MulOpposite.op_add, Pi.add_apply]
  map_smul' r t := by
    funext i
    change MulOpposite.op ((MulOpposite.unop r ≫ t) ≫ biproduct.π (fun _ : Fin n => P) i) =
      MulOpposite.op (MulOpposite.unop r ≫ (t ≫ biproduct.π (fun _ : Fin n => P) i))
    rw [Category.assoc]
  left_inv t := by
    apply biproduct.hom_ext
    intro i
    simp [Preadditive.sum_comp, Category.assoc, biproduct.ι_π, comp_ite]
  right_inv v := by
    funext i
    simp [Preadditive.sum_comp, Category.assoc, biproduct.ι_π, comp_ite, apply_ite]

end BGG.CategoryO
