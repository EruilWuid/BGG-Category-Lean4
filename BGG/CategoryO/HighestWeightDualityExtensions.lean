import BGG.CategoryO.HighestWeightDualityHom
import BGG.CategoryO.NativeVermaExtensions

set_option maxHeartbeats 4000000
set_option backward.defeqAttrib.useBackward true
noncomputable section
namespace BGG
open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
universe u w
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
namespace HighestWeightDuality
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

abbrev dualVermaObj (ν : H →ₗ[K] K) :=
  CategoryODuality.obj H Δ τ hτ (NativeVermaExtensions.vermaObj H Δ ν)

 theorem dualVermaObj_weight_le (ν χ : H →ₗ[K] K)
    (v : (dualVermaObj H Δ τ hτ ν).obj)
    (hv : ∀ h : H, UniversalEnvelopingAlgebra.ι K (h:L) • v = χ h • v) (hn : v ≠ 0) :
    WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) χ ν := by
  letI := Verma.lieRingModule H Δ ν
  letI := Verma.lieModule H Δ ν
  letI := τ.dualLieRingModule (M := Verma.Space H Δ ν)
  letI := τ.dualLieModule (M := Verma.Space H Δ ν)
  letI := τ.weightDualEnvelopingModule (M := Verma.Space H Δ ν) H (adjoint_weightSemisimple H)
  change τ.weightDualSubmodule (M := Verma.Space H Δ ν) H (adjoint_weightSemisimple H) at v
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L
    (τ.weightDualSubmodule (M := Verma.Space H Δ ν) H (adjoint_weightSemisimple H)))
  change ∀ h : H, UniversalEnvelopingAlgebra.ι K (h:L) • v =
    algebraMap K (UniversalEnvelopingAlgebra K L) (χ h) • v at hv
  have helper := Verma.dual_weight_le_highest H Δ τ hτ ν χ
  apply helper v ?_ hn
  rw [LieModule.mem_weightSpace]
  intro h
  have he := hv h
  rw [algebraMap_smul] at he
  exact (envelopingModule_ι_smul _ _ _).symm.trans he


/-- Weight lifting splits the extension whenever the quotient weight is not
strictly below the dual Verma kernel weight. -/
theorem splits_of_not_lt
    {S : ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ))} (hS : S.ShortExact)
    (μ ν : H →ₗ[K] K)
    (hnot : ¬ (WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν ∧ μ ≠ ν))
    (e₁ : dualVermaObj H Δ τ hτ ν ≅ S.X₁)
    (e₃ : S.X₃ ≅ NativeVermaExtensions.vermaObj H Δ μ) :
    Nonempty S.Splitting := by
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
      have hz := (NativeVermaExtensions.shortExact_function_exact H Δ hS
        (S.f.hom.hom (e₁.hom.hom.hom y))).mpr ⟨e₁.hom.hom.hom y, rfl⟩
      rw [hz, map_zero]
  have hO : IsInCategoryO K L H (nPos H Δ) S.X₂.obj := S.X₂.property
  have hsplits : ∃ s : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] S.X₂.obj,
      q.comp s = LinearMap.id := by
    apply hO.verma_surjection_splits_of_kernel_weights H Δ μ q hq
    intro i v hv0 hv
    obtain ⟨w,hw⟩ := (hex v).mp hv0
    by_cases hw0 : w = 0
    · simpa [hw0] using hw.symm
    have hweight : ∀ h : H, UniversalEnvelopingAlgebra.ι K (h:L) • w =
        (μ + (generatorBasis H Δ).baseSupp i) h • w := by
      intro h
      apply hf
      have hfs := (f.restrictScalars K).map_smul ((μ + (generatorBasis H Δ).baseSupp i) h) w
      change f (_ • w) = _ • f w at hfs
      rw [map_smul, hfs, hw, hv]
    have hle := dualVermaObj_weight_le H Δ τ hτ ν _ w hweight hw0
    rw [generatorBasis_baseSupp] at hle
    have hstep := weightLE_add_simpleRoot (k:=K)
      (fun j : Δ.support => (rootSystem H).root j) μ i
    have hne : μ ≠ ν := by
      intro he
      subst ν
      have heq := weightLE_antisymm Δ.linearIndepOn_root hstep hle
      have hz : (rootSystem H).root i = 0 :=
        add_left_cancel (heq.symm.trans (add_zero μ).symm)
      have hLI : LinearIndependent K (fun j : Δ.support => (rootSystem H).root j) := Δ.linearIndepOn_root
      exact hLI.ne_zero i hz
    exact (hnot ⟨weightLE_trans hstep hle, hne⟩).elim
  obtain ⟨s, hs⟩ := hsplits
  let s' : S.X₃ ⟶ S.X₂ :=
    ObjectProperty.homMk (ModuleCat.ofHom (s.comp e₃.hom.hom.hom))
  have hs' : s' ≫ S.g = 𝟙 S.X₃ := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (ModuleCat.mono_iff_injective e₃.hom.hom).mp inferInstance
    exact LinearMap.congr_fun hs (e₃.hom.hom.hom x)
  exact ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact s' hs' hS.mono_f⟩


/-- Every actual category-O extension of a Verma by a dual Verma splits. -/
theorem verma_dualVerma_extension_splits
    {S : ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ))} (hS : S.ShortExact)
    (μ ν : H →ₗ[K] K)
    (e₁ : dualVermaObj H Δ τ hτ ν ≅ S.X₁)
    (e₃ : S.X₃ ≅ NativeVermaExtensions.vermaObj H Δ μ) :
    Nonempty S.Splitting := by
  classical
  by_cases hnot : ¬ (WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν ∧ μ ≠ ν)
  · exact splits_of_not_lt H Δ τ hτ hS μ ν hnot e₁ e₃
  have hμν := not_not.mp hnot
  have hnot' : ¬ (WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) ν μ ∧ ν ≠ μ) := by
    rintro ⟨hle, _⟩
    exact hμν.2 (weightLE_antisymm Δ.linearIndepOn_root hμν.1 hle)
  let D := CategoryODuality.functor H Δ τ hτ
  let T := S.op.map D
  have hT : T.ShortExact := hS.op.map_of_exact D
  let e₁' : dualVermaObj H Δ τ hτ μ ≅ T.X₁ := D.mapIso e₃.op
  let e₃' : T.X₃ ≅ NativeVermaExtensions.vermaObj H Δ ν :=
    (D.mapIso e₁.op) ≪≫ (CategoryODuality.evalIso H Δ τ hτ
      (NativeVermaExtensions.vermaObj H Δ ν)).symm
  obtain ⟨t⟩ := splits_of_not_lt H Δ τ hτ hT ν μ hnot' e₁' e₃'
  let ts : D.obj (Opposite.op S.X₁) ⟶ D.obj (Opposite.op S.X₂) := t.s
  have hts : ts ≫ D.map S.f.op = 𝟙 (D.obj (Opposite.op S.X₁)) := t.s_g
  let r : S.X₂ ⟶ S.X₁ := (D.preimage ts).unop
  have hr : S.f ≫ r = 𝟙 S.X₁ := by
    have hh : D.preimage ts ≫ S.f.op = 𝟙 (Opposite.op S.X₁) := by
      apply D.map_injective
      calc
        _ = D.map (D.preimage ts) ≫ D.map S.f.op := D.map_comp _ _
        _ = ts ≫ D.map S.f.op := congrArg (fun a => a ≫ D.map S.f.op) (D.map_preimage ts)
        _ = 𝟙 (D.obj (Opposite.op S.X₁)) := hts
        _ = D.map (𝟙 (Opposite.op S.X₁)) := (D.map_id _).symm
    exact congrArg Quiver.Hom.unop hh
  exact ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hr hS.epi_g⟩

/-- Humphreys 3.3(d) as a zero native derived-category extension class. -/
theorem verma_dualVerma_extClass_eq_zero
    [HasExt.{w} (CategoryO.{u,u,u} K L H (nPos H Δ))]
    {S : ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ))} (hS : S.ShortExact)
    (μ ν : H →ₗ[K] K)
    (e₁ : dualVermaObj H Δ τ hτ ν ≅ S.X₁)
    (e₃ : S.X₃ ≅ NativeVermaExtensions.vermaObj H Δ μ) :
    hS.extClass = 0 :=
  (extClass_eq_zero_iff_splitting hS).mpr
    (verma_dualVerma_extension_splits H Δ τ hτ hS μ ν e₁ e₃)
end HighestWeightDuality
end BGG





