import BGG.CategoryO.ExtYoneda
import BGG.CategoryO.HighestWeightDualityExtensions

/-! Native Ext-one groups for the actual highest-weight objects of category O. -/
noncomputable section
namespace BGG.HighestWeightExt
open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
universe u w
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [HasExt.{w} (CategoryO.{u,u,u} K L H (nPos H Δ))]
  [EnoughProjectives (CategoryO.{u,u,u} K L H (nPos H Δ))]

/-- The native self-extension group of a Verma object is zero. -/
theorem verma_self_subsingleton (μ : H →ₗ[K] K) :
    Subsingleton (Ext (NativeVermaExtensions.vermaObj H Δ μ)
      (NativeVermaExtensions.vermaObj H Δ μ) 1) := by
  apply ext1_subsingleton_of_split_extensions
  intro S hS e₁ e₃
  exact (extClass_eq_zero_iff_splitting hS).mp
    (NativeVermaExtensions.self_extClass_eq_zero H Δ hS μ e₁ e₃)

/-- A simple highest weight below the Verma highest weight has zero native Ext-one. -/
theorem verma_simple_subsingleton (μ ν : H →ₗ[K] K)
    (hle : WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) ν μ) :
    Subsingleton (Ext (NativeVermaExtensions.vermaObj H Δ μ)
      (NativeVermaExtensions.simpleObj H Δ ν) 1) := by
  apply ext1_subsingleton_of_split_extensions
  intro S hS e₁ e₃
  exact (extClass_eq_zero_iff_splitting hS).mp
    (NativeVermaExtensions.verma_simple_extClass_eq_zero H Δ hS μ ν hle e₁ e₃)

/-- Native Ext-one vanishes for every Verma and every dual Verma. -/
theorem verma_dualVerma_subsingleton (τ : LieAntiInvolution K L)
    (hτ : ∀ h : H, τ.toLinearMap h = h) (μ ν : H →ₗ[K] K) :
    Subsingleton (Ext (NativeVermaExtensions.vermaObj H Δ μ)
      (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) 1) := by
  apply ext1_subsingleton_of_split_extensions
  intro S hS e₁ e₃
  exact HighestWeightDuality.verma_dualVerma_extension_splits H Δ τ hτ hS μ ν e₁ e₃
end BGG.HighestWeightExt
