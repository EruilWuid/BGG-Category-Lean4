import BGG.CategoryO.HighestWeightExt
import BGG.CategoryO.FiniteLengthProjectiveCover
import BGG.Verma.MaximalHom
import Mathlib.CategoryTheory.Abelian.ShortExact

/-! The native self-extension group of a simple highest-weight object vanishes. -/
noncomputable section
namespace BGG.SimpleSelfExt
open CategoryTheory CategoryTheory.Abelian BGG.Lie.RootTriangular LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true
attribute [local reducible] FiniteLengthProjectiveCover.subObj
  NativeVermaExtensions.vermaObj NativeVermaExtensions.simpleObj
universe u w
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

@[reducible] def maximalObj (μ : H →ₗ[K] K) : CategoryO.{u,u,u} K L H (nPos H Δ) :=
  FiniteLengthProjectiveCover.subObj H Δ (NativeVermaExtensions.vermaObj H Δ μ)
    (Verma.maximalSubmodule H Δ μ)

@[reducible] def simpleQuotientSequence (μ : H →ₗ[K] K) :
    ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ)) := by
  let Q := Verma.maximalSubmodule H Δ μ
  let f : maximalObj H Δ μ ⟶ NativeVermaExtensions.vermaObj H Δ μ :=
    ObjectProperty.homMk (ModuleCat.ofHom Q.subtype)
  let q : NativeVermaExtensions.vermaObj H Δ μ ⟶ NativeVermaExtensions.simpleObj H Δ μ :=
    ObjectProperty.homMk (ModuleCat.ofHom Q.mkQ)
  exact ShortComplex.mk f q (by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (Submodule.Quotient.mk_eq_zero Q).mpr z.property)

theorem simpleQuotientSequence_shortExact (μ : H →ₗ[K] K) :
    (simpleQuotientSequence H Δ μ).ShortExact := by
  let Q := Verma.maximalSubmodule H Δ μ
  let S := simpleQuotientSequence H Δ μ
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (categoryOInclusion K L H (nPos H Δ))
  apply ModuleCat.shortComplex_shortExact
  · change Function.Exact Q.subtype Q.mkQ
    intro x
    constructor
    · intro hx
      exact ⟨⟨x,(Submodule.Quotient.mk_eq_zero Q).mp hx⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero Q).mpr y.property
  · exact Q.subtype_injective
  · exact Q.mkQ_surjective

theorem maximalObj_hom_self_simple_eq_zero (μ : H →ₗ[K] K)
    (f : maximalObj H Δ μ ⟶ NativeVermaExtensions.simpleObj H Δ μ) : f = 0 := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact Verma.maximal_hom_self_simple_eq_zero H Δ μ f.hom.hom

/-- Humphreys 3.1(d) for the actual native Ext-one group. -/
theorem simple_self_subsingleton
    [HasExt.{w} (CategoryO.{u,u,u} K L H (nPos H Δ))]
    [EnoughProjectives (CategoryO.{u,u,u} K L H (nPos H Δ))]
    (μ : H →ₗ[K] K) :
    Subsingleton (Ext (NativeVermaExtensions.simpleObj H Δ μ)
      (NativeVermaExtensions.simpleObj H Δ μ) 1) := by
  exact ext1_subsingleton_of_kernel_hom_zero (simpleQuotientSequence_shortExact H Δ μ)
    (NativeVermaExtensions.simpleObj H Δ μ) (maximalObj_hom_self_simple_eq_zero H Δ μ)
    (HighestWeightExt.verma_simple_subsingleton H Δ μ μ (weightLE_refl _ _))
end BGG.SimpleSelfExt
