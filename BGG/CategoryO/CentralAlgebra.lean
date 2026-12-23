import BGG.CategoryO.CentralProjective
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.CategoryTheory.Preadditive.Yoneda.Projective
import Mathlib.CategoryTheory.Abelian.Exact

/-! The actual endomorphism algebra and its exact Hom representation. -/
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

/-- The actual endomorphism algebra of any object of the central-character category. -/
abbrev centralEndAlgebra (P : CentralCategory H Δ χ) := End P

/-- This algebra is finite-dimensional, as an actual Hom space in O. -/
theorem centralEndAlgebra_finite (P : CentralCategory H Δ χ) :
    Module.Finite K (centralEndAlgebra H Δ χ P) :=
  centralCategory_hom_finite H Δ χ P P

/-- Hom from P is an actual module-valued functor, with right End(P) action. -/
def centralHomFunctor (P : CentralCategory H Δ χ) :
    CentralCategory H Δ χ ⥤ ModuleCat.{u} (centralEndAlgebra H Δ χ P)ᵐᵒᵖ :=
  preadditiveCoyonedaObj P

instance centralHomFunctor_additive (P : CentralCategory H Δ χ) :
    (centralHomFunctor H Δ χ P).Additive :=
  inferInstanceAs (preadditiveCoyonedaObj P).Additive

instance centralHomFunctor_preservesLimits (P : CentralCategory H Δ χ) :
    PreservesLimits (centralHomFunctor H Δ χ P) :=
  inferInstanceAs (PreservesLimits (preadditiveCoyonedaObj P))

instance centralHomFunctor_preservesEpimorphisms (P : CentralCategory H Δ χ) [Projective P] :
    (centralHomFunctor H Δ χ P).PreservesEpimorphisms :=
  (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyonedaObj P).mp inferInstance

/-- Projectivity makes the actual Hom representation exact. -/
instance centralHomFunctor_preservesHomology (P : CentralCategory H Δ χ) [Projective P] :
    (centralHomFunctor H Δ χ P).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

instance centralHomFunctor_preservesFiniteColimits (P : CentralCategory H Δ χ) [Projective P] :
    PreservesFiniteColimits (centralHomFunctor H Δ χ P) := by
  letI : ∀ {X Y : CentralCategory H Δ χ} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) (centralHomFunctor H Δ χ P) :=
    fun f => Functor.PreservesHomology.preservesCokernel (centralHomFunctor H Δ χ P) f
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

/-- The algebra's scalar action is precisely the original K-linear Hom action. -/
theorem centralHomFunctor_algebraMap_smul (P M : CentralCategory H Δ χ) (c : K)
    (f : P ⟶ M) : (algebraMap K (centralEndAlgebra H Δ χ P)ᵐᵒᵖ c) • f = c • f := by
  change (algebraMap K (End P) c) ≫ f = c • f
  rw [Algebra.algebraMap_eq_smul_one]
  change (c • 𝟙 P) ≫ f = c • f
  simp

/-- The target module is finite-dimensional for the canonical algebra scalar restriction. -/
theorem centralHomFunctor_obj_finite (P M : CentralCategory H Δ χ) :
    letI : Module K ((centralHomFunctor H Δ χ P).obj M) :=
      Module.compHom _ (algebraMap K (centralEndAlgebra H Δ χ P)ᵐᵒᵖ)
    Module.Finite K ((centralHomFunctor H Δ χ P).obj M) := by
  let original : Module K (P ⟶ M) := inferInstance
  have he : Module.compHom (P ⟶ M) (algebraMap K (centralEndAlgebra H Δ χ P)ᵐᵒᵖ) =
      original := by
    apply Module.ext'
    intro c f
    exact centralHomFunctor_algebraMap_smul H Δ χ P M c f
  change @Module.Finite K (P ⟶ M) _ _
    (Module.compHom (P ⟶ M) (algebraMap K (centralEndAlgebra H Δ χ P)ᵐᵒᵖ))
  rw [he]
  exact centralCategory_hom_finite H Δ χ P M

end BGG.CategoryO
