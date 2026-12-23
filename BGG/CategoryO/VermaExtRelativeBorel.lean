import BGG.CategoryO.ExtRestrictionComparison
import BGG.CategoryO.RelativeBorelLineHom
import BGG.CategoryO.RelativeBorelPreservesInjectives
import BGG.CategoryO.ProjectiveEnoughInjectives

/-! The natural comparison of Verma Ext with Ext from the actual relative Borel line. -/

noncomputable section

namespace BGG.VermaExtRelativeBorel

open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular RelativeBorel
open scoped ModuleCat.Algebra

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "O" => CategoryO K L H (nPos H Δ)
local notation "W" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)
local notation "V" => NativeVermaExtensions.vermaObj H Δ μ
local notation "R" => fromO H Δ

attribute [local instance] ExtFinite.extFinite_enoughProjectives ExtFinite.extFinite_hasExt

local instance relativeHasExt :
    HasExt.{u+1} (RelativeWeightModules.Category.{u,u,u} K (bPos H Δ) (cartan H Δ)) :=
  HasExt.standard _

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- Restriction and the Verma generator give a natural linear equivalence on the native Ext groups. -/
def extEquiv (N : O) (n : ℕ) :
    Ext.{u} V N n ≃ₗ[K] Ext.{u+1} (line H Δ μ) ((R).obj N) n := by
  letI : EnoughInjectives O := CategoryO.enoughInjectives H Δ
  exact ExtRestrictionComparison.comparisonEquiv K (R) (generatorMap H Δ μ)
    (hom_comparison H Δ μ) (fun I hI n => by
      letI := hI
      letI : Injective ((R).obj I) := fromO_injective H Δ I
      exact Ext.subsingleton_of_injective (line H Δ μ) ((R).obj I) n) n N

/-- The comparison agrees with postcomposition in the module argument. -/
theorem extEquiv_natural {N N' : O} (f : N ⟶ N') (n : ℕ) (x : Ext.{u} V N n) :
    extEquiv H Δ μ N' n (x.comp (Ext.mk₀ f) (add_zero n)) =
      (extEquiv H Δ μ N n x).comp (Ext.mk₀ ((R).map f)) (add_zero n) := by
  change ExtRestrictionComparison.comparison K (R) (generatorMap H Δ μ) N' n
    (x.comp (Ext.mk₀ f) (add_zero n)) =
    (ExtRestrictionComparison.comparison K (R) (generatorMap H Δ μ) N n x).comp
      (Ext.mk₀ ((R).map f)) (add_zero n)
  rw [ExtRestrictionComparison.comparison_comp,Ext.mapExactFunctor_mk₀]

end BGG.VermaExtRelativeBorel