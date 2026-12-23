import BGG.CategoryO.NativeVermaExtensions
import BGG.CategoryO.ExtYoneda
import BGG.CategoryO.ProjectiveEnough

/-! Native Ext-one for every actual highest-weight quotient, not only simple quotients. -/
noncomputable section
namespace BGG.NativeHighestExtensions
open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true
attribute [local reducible] NativeVermaExtensions.vermaObj
universe u w
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] NativeVermaExtensions.scalarModule NativeVermaExtensions.scalarTower
  NativeVermaExtensions.scalarComm
abbrev O := CategoryO.{u,u,u} K L H (nPos H Δ)

/-- Humphreys 3.1(a): the kernel may be any actual quotient of a Verma object. -/
theorem quotient_extClass_eq_zero [HasExt.{w} (O H Δ)] {Y : O H Δ}
    (μ ν : H →ₗ[K] K) (r : NativeVermaExtensions.vermaObj H Δ ν ⟶ Y) [Epi r]
    (hnot : ¬ (WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν ∧ μ ≠ ν))
    {S : ShortComplex (O H Δ)} (hS : S.ShortExact)
    (e₁ : Y ≅ S.X₁) (e₃ : S.X₃ ≅ NativeVermaExtensions.vermaObj H Δ μ) :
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
      obtain ⟨y, hy⟩ := (NativeVermaExtensions.shortExact_function_exact H Δ hS x).mp hg
      refine ⟨e₁.inv.hom.hom y, ?_⟩
      change S.f.hom.hom (e₁.hom.hom.hom (e₁.inv.hom.hom y)) = x
      have he := congrArg (fun b : S.X₁ ⟶ S.X₁ => b.hom.hom y) e₁.inv_hom_id
      change e₁.hom.hom.hom (e₁.inv.hom.hom y) = y at he
      rw [he]
      exact hy
    · rintro ⟨y, rfl⟩
      change e₃.hom.hom.hom (S.g.hom.hom (S.f.hom.hom _)) = 0
      have hz := (NativeVermaExtensions.shortExact_function_exact H Δ hS (S.f.hom.hom (e₁.hom.hom.hom y))).mpr ⟨e₁.hom.hom.hom y, rfl⟩
      rw [hz, map_zero]
  have hO : IsInCategoryO K L H (nPos H Δ) S.X₂.obj := S.X₂.property
  let r' := r.hom.hom
  have hr' : Function.Surjective r' := (categoryO_epi_iff_surjective H (nPos H Δ) r).mp inferInstance
  obtain ⟨s, hs⟩ := hO.verma_extension_splits_of_not_lt H Δ μ ν r' hr' hnot f q hf hq hex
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


/-- The whole native Ext-one group vanishes, using enough projectives proved for O. -/
theorem quotient_ext_subsingleton [IsAlgClosed K] [HasExt.{w} (O H Δ)] {Y : O H Δ}
    (μ ν : H →ₗ[K] K) (r : NativeVermaExtensions.vermaObj H Δ ν ⟶ Y) [Epi r]
    (hnot : ¬ (WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν ∧ μ ≠ ν)) :
    Subsingleton (Ext (NativeVermaExtensions.vermaObj H Δ μ) Y 1) := by
  letI := CategoryO.enoughProjectives H Δ
  apply ext1_subsingleton_of_split_extensions
  intro S hS e₁ e₃
  exact (extClass_eq_zero_iff_splitting hS).mp
    (quotient_extClass_eq_zero H Δ μ ν r hnot hS e₁ e₃)
end BGG.NativeHighestExtensions
