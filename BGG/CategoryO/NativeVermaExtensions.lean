import BGG.CategoryO.ExtSplitting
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
local instance scalarModule (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) : Module K M :=
  Module.compHom M (algebraMap K (UniversalEnvelopingAlgebra K L))
local instance scalarTower (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) :
    IsScalarTower K (UniversalEnvelopingAlgebra K L) M :=
  IsScalarTower.of_compHom K (UniversalEnvelopingAlgebra K L) M
local instance scalarComm (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) :
    SMulCommClass (UniversalEnvelopingAlgebra K L) K M :=
  ⟨fun a c m => by
    change a • (algebraMap K (UniversalEnvelopingAlgebra K L) c • m) =
      algebraMap K (UniversalEnvelopingAlgebra K L) c • (a • m)
    rw [smul_smul, smul_smul, Algebra.commutes c a]⟩

def vermaObj (μ : H →ₗ[K] K) : CategoryO.{u,u,u} K L H (nPos H Δ) :=
  ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) (Verma.Space H Δ μ),
    CategoryODuality.property_of_membership H (nPos H Δ) (Verma.isInCategoryO H Δ μ)⟩


def simpleObj (μ : H →ₗ[K] K) : CategoryO.{u,u,u} K L H (nPos H Δ) :=
  ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) (Verma.SimpleQuotient H Δ μ),
    CategoryODuality.property_of_membership H (nPos H Δ)
      (Verma.simpleQuotient_isInCategoryO H Δ μ)⟩
theorem shortExact_function_exact
    {S : ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ))} (hS : S.ShortExact) :
    Function.Exact S.f.hom.hom S.g.hom.hom := by
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (S.map (categoryOInclusion K L H (nPos H Δ)))).mp
      (hS.map_of_exact (categoryOInclusion K L H (nPos H Δ))).exact

/-- An actual native-category short exact self-extension of a Verma module
has zero native derived-category extension class. End objects may be supplied
through isomorphisms, so no equality of bundled module structures is required. -/
theorem self_extClass_eq_zero
    [HasExt.{w} (CategoryO.{u,u,u} K L H (nPos H Δ))]
    {S : ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ))} (hS : S.ShortExact)
    (μ : H →ₗ[K] K) (e₁ : vermaObj H Δ μ ≅ S.X₁)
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
  obtain ⟨s, hs⟩ := hO.verma_self_extension_splits H Δ μ f q hf hq hex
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

/-- The native extension class version of Humphreys 3.1(b). -/
theorem verma_simple_extClass_eq_zero
    [HasExt.{w} (CategoryO.{u,u,u} K L H (nPos H Δ))]
    {S : ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ))} (hS : S.ShortExact)
    (μ ν : H →ₗ[K] K)
    (hle : WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) ν μ)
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
  obtain ⟨s, hs⟩ := hO.verma_simple_extension_splits_of_le H Δ μ ν hle f q hf hq hex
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
end BGG
