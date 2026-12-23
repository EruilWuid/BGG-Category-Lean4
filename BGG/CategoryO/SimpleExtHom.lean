import BGG.CategoryO.SimpleSelfExt
import BGG.CategoryO.ExtHomBoundary
import BGG.CategoryO.ProjectiveEnough
import BGG.Verma.SimpleHom
import BGG.CategoryO.Duality
import BGG.CategoryO.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
namespace BGG
open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
universe u w
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

namespace NativeVermaExtensions
attribute [local instance] scalarModule scalarTower scalarComm

/-- The native extension class version of Humphreys 3.1(b). -/
theorem verma_simple_extClass_eq_zero_of_not_lt
    [HasExt.{w} (CategoryO.{u,u,u} K L H (nPos H Δ))]
    {S : ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ))} (hS : S.ShortExact)
    (μ ν : H →ₗ[K] K)
    (hnot : ¬ (WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν ∧ μ ≠ ν))
    (e₁ : simpleObj H Δ ν ≅ S.X₁)
    (e₃ : S.X₃ ≅ vermaObj H Δ μ) :
    hS.extClass = 0 := by
  let f := S.f.hom.hom.comp e₁.hom.hom.hom
  let q := e₃.hom.hom.hom.comp S.g.hom.hom
  have hf : Function.Injective f := by
    exact ((categoryO_mono_iff_injective H (nPos H Δ) S.f).mp hS.mono_f).comp
      ((ModuleCat.mono_iff_injective e₁.hom.hom).mp inferInstance)
  have hq : Function.Surjective q := by
    exact ((ModuleCat.epi_iff_surjective e₃.hom.hom).mp inferInstance).comp
      ((categoryO_epi_iff_surjective H (nPos H Δ) S.g).mp hS.epi_g)
  have hex : Function.Exact f q := by
    intro x
    constructor
    · intro hx
      have hg : S.g.hom.hom x = 0 := by
        apply (ModuleCat.mono_iff_injective e₃.hom.hom).mp inferInstance
        exact hx.trans (map_zero _).symm
      obtain ⟨y, hy⟩ := (shortExact_function_exact H Δ hS x).mp hg
      refine ⟨e₁.inv.hom.hom y, ?_⟩
      change S.f.hom.hom (e₁.hom.hom.hom (e₁.inv.hom.hom y)) = x
      have he := congrArg (fun b : S.X₁ ⟶ S.X₁ => b.hom.hom y) e₁.inv_hom_id
      change e₁.hom.hom.hom (e₁.inv.hom.hom y) = y at he
      rw [he]
      exact hy
    · rintro ⟨y, rfl⟩
      change e₃.hom.hom.hom (S.g.hom.hom (S.f.hom.hom _)) = 0
      have hz := (shortExact_function_exact H Δ hS (S.f.hom.hom (e₁.hom.hom.hom y))).mpr ⟨e₁.hom.hom.hom y, rfl⟩
      rw [hz, map_zero]
  have hO : IsInCategoryO K L H (nPos H Δ) S.X₂.obj := S.X₂.property
  obtain ⟨s, hs⟩ := hO.verma_extension_splits_of_not_lt H Δ μ ν
    (Verma.maximalSubmodule H Δ ν).mkQ (Verma.maximalSubmodule H Δ ν).mkQ_surjective hnot f q hf hq hex
  let s' : S.X₃ ⟶ S.X₂ :=
    ObjectProperty.homMk (ModuleCat.ofHom (s.comp e₃.hom.hom.hom))
  apply extClass_eq_zero_of_section hS s'
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (ModuleCat.mono_iff_injective e₃.hom.hom).mp inferInstance
  have hv := LinearMap.congr_fun hs (e₃.hom.hom.hom x)
  exact hv


end NativeVermaExtensions


namespace SimpleExtHom
open scoped ModuleCat.Algebra
set_option allowUnsafeReducibility true
attribute [local reducible] NativeVermaExtensions.vermaObj NativeVermaExtensions.simpleObj

/-- The native Verma-to-simple Hom vanishes away from equality of highest weights. -/
theorem verma_simple_hom_eq_zero (μ ν : H →ₗ[K] K) (hne : μ ≠ ν)
    (f : NativeVermaExtensions.vermaObj H Δ μ ⟶ NativeVermaExtensions.simpleObj H Δ ν) : f = 0 := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact Verma.hom_simple_eq_zero_of_ne H Δ μ ν hne f.hom.hom

variable [IsAlgClosed K]

/-- Verma-to-simple Ext-one vanishes unless its highest weights are strictly increasing.
Enough projectives is supplied by the construction for the original category O. -/
theorem verma_simple_ext_subsingleton_of_not_lt
    [HasExt.{w} (CategoryO.{u,u,u} K L H (nPos H Δ))]
    (μ ν : H →ₗ[K] K)
    (hnot : ¬ (WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν ∧ μ ≠ ν)) :
    Subsingleton (Ext (NativeVermaExtensions.vermaObj H Δ μ)
      (NativeVermaExtensions.simpleObj H Δ ν) 1) := by
  letI := CategoryO.enoughProjectives H Δ
  apply ext1_subsingleton_of_split_extensions
  intro S hS e₁ e₃
  exact (extClass_eq_zero_iff_splitting hS).mp
    (NativeVermaExtensions.verma_simple_extClass_eq_zero_of_not_lt H Δ hS μ ν hnot e₁ e₃)

/-- Humphreys 3.1(c): the actual Ext-one space is linearly the Hom space out of the
maximal Verma kernel. The equivalence is the inverse of the genuine connecting map. -/
def simpleExtHomEquiv
    [HasExt.{w} (CategoryO.{u,u,u} K L H (nPos H Δ))]
    (μ ν : H →ₗ[K] K) (hne : μ ≠ ν)
    (hnot : ¬ (WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν ∧ μ ≠ ν)) :
    Ext (NativeVermaExtensions.simpleObj H Δ μ) (NativeVermaExtensions.simpleObj H Δ ν) 1 ≃ₗ[K]
      (SimpleSelfExt.maximalObj H Δ μ ⟶ NativeVermaExtensions.simpleObj H Δ ν) := by
  exact (homKernelExt1Equiv (R:=K) (SimpleSelfExt.simpleQuotientSequence_shortExact H Δ μ)
    (NativeVermaExtensions.simpleObj H Δ ν) (verma_simple_hom_eq_zero H Δ μ ν hne)
    (verma_simple_ext_subsingleton_of_not_lt H Δ μ ν hnot)).symm


/-- Forgetting the two native categorical wrappers is linear over the base field. -/
def maximalHomLinearEquiv (μ ν : H →ₗ[K] K) :
    (SimpleSelfExt.maximalObj H Δ μ ⟶ NativeVermaExtensions.simpleObj H Δ ν) ≃ₗ[K]
      (Verma.maximalSubmodule H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ ν) where
  toFun f := f.hom.hom
  invFun f := ObjectProperty.homMk (ModuleCat.ofHom f)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c f := by
    ext x
    change (algebraMap K (UniversalEnvelopingAlgebra K L) c) • f.hom.hom x = c • f.hom.hom x
    exact algebraMap_smul (UniversalEnvelopingAlgebra K L) c (f.hom.hom x)

/-- The Ext--Hom identification with an explicit enveloping-linear Hom space. -/
def simpleExtRawHomEquiv
    [HasExt.{w} (CategoryO.{u,u,u} K L H (nPos H Δ))]
    (μ ν : H →ₗ[K] K) (hne : μ ≠ ν)
    (hnot : ¬ (WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν ∧ μ ≠ ν)) :
    Ext (NativeVermaExtensions.simpleObj H Δ μ) (NativeVermaExtensions.simpleObj H Δ ν) 1 ≃ₗ[K]
      (Verma.maximalSubmodule H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ ν) :=
  (simpleExtHomEquiv H Δ μ ν hne hnot).trans (maximalHomLinearEquiv H Δ μ ν)

end SimpleExtHom
end BGG
