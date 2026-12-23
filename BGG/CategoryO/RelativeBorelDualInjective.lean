import BGG.CategoryO.RelativeBorelDualWeights
import BGG.CategoryO.RelativeBorelCEGenerators

/-! A Borel weight-module map to a restricted dual Verma extends across monomorphisms. -/

noncomputable section

namespace BGG.RelativeBorelDual

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular RelativeBorel WeightHomogeneous
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "Hᵇ" => cartan H Δ
local notation "Uᵇ" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "U₊" => UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "W" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)
local notation "P" => positiveRestriction H Δ
local notation "Q" => restricted H Δ μ
local notation "D" => full H Δ μ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

/-- Positive restriction does not change the scalar vector space of a Borel module. -/
def positiveScalars (X : ModuleCat.{u} Uᵇ) : (P).obj X ≃ₗ[K] X where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    let a : X := x
    change PBW.envelopingMap (BorelFlag.positiveInclusion H Δ) (algebraMap K U₊ r) • a =
      algebraMap K Uᵇ r • a
    rw [AlgHom.commutes]

/-- Regard a positive-equivariant map as a scalar-linear map of the original modules. -/
def fieldMap {X Y : ModuleCat.{u} Uᵇ} (f : (P).obj X →ₗ[U₊] (P).obj Y) : X →ₗ[K] Y :=
  (positiveScalars H Δ Y).toLinearMap.comp
    ((f.restrictScalars K).comp (positiveScalars H Δ X).symm.toLinearMap)

theorem fieldMap_iota {X Y : ModuleCat.{u} Uᵇ} (f : (P).obj X →ₗ[U₊] (P).obj Y)
    (b : nPos H Δ) (x : X) :
    fieldMap H Δ f (UniversalEnvelopingAlgebra.ι K (BorelFlag.positiveInclusion H Δ b) • x) =
      UniversalEnvelopingAlgebra.ι K (BorelFlag.positiveInclusion H Δ b) • fieldMap H Δ f x := by
  let z := (positiveScalars H Δ X).symm x
  have hf := congrArg (positiveScalars H Δ Y) (f.map_smul (UniversalEnvelopingAlgebra.ι K b) z)
  change fieldMap H Δ f (PBW.envelopingMap (BorelFlag.positiveInclusion H Δ) (UniversalEnvelopingAlgebra.ι K b) • x) =
    PBW.envelopingMap (BorelFlag.positiveInclusion H Δ) (UniversalEnvelopingAlgebra.ι K b) • fieldMap H Δ f x at hf
  rw [PBW.envelopingMap_iota] at hf
  exact hf

/-- Choose the Cartan-preserving part of a positive-equivariant map into the full dual. -/
def selectBorel (Y : W) (f : (P).obj Y.obj →ₗ[U₊] (P).obj D) : Y.obj →ₗ[Uᵇ] (Q).obj := by
  let F := fieldMap H Δ f
  let π := chooseWeight H Δ μ
  let s := select Y.property π (0 : Hᵇ →ₗ[K] K) F
  apply RelativeBorelFreeCE.of_generators H Δ s
  · intro h y
    let b := BorelFlag.cartanInclusion H Δ h
    let i := EnvelopingHomogeneous.generator (K := K) (L := bPos H Δ) Y.obj b
    let r := EnvelopingHomogeneous.generator (K := K) (L := bPos H Δ) (Q).obj b
    have he : s.comp i = r.comp s := by
      apply linearMap_ext_weight Y.property
      intro χ v
      let t := cartanEquiv H Δ h
      have hv := (LieModule.mem_weightSpace χ v.val).mp v.property t
      change i v.val = χ t • v.val at hv
      have hs : s v.val ∈ LieModule.weightSpace (Q).obj χ := by
        change select Y.property π (0 : Hᵇ →ₗ[K] K) F v.val ∈ _
        rw [select_apply_weight,zero_add]
        exact chooseWeight_weight H Δ μ χ (F v.val)
      have hr := (LieModule.mem_weightSpace χ (s v.val)).mp hs t
      change r (s v.val) = χ t • s v.val at hr
      change s (i v.val) = r (s v.val)
      rw [hv,hr,s.map_smul]
    exact LinearMap.congr_fun he y
  · intro x y
    let b := (negativeRootBasis H Δ).map (Chevalley.nilradicalEquiv H Δ).symm.toLinearEquiv
    let pos := (BorelFlag.positiveInclusion H Δ).toLinearMap
    let a : nPos H Δ →ₗ[K] (Y.obj →ₗ[K] (Q).obj) :=
      (s.compRight K).comp ((EnvelopingHomogeneous.generator (K := K) (L := bPos H Δ) Y.obj).comp pos)
    let c : nPos H Δ →ₗ[K] (Y.obj →ₗ[K] (Q).obj) :=
      { toFun := fun x => (EnvelopingHomogeneous.generator (K := K) (L := bPos H Δ) (Q).obj (pos x)).comp s
        map_add' := by intro x y; rw [pos.map_add,map_add,LinearMap.add_comp]
        map_smul' := by intro r x; rw [pos.map_smul,map_smul,LinearMap.smul_comp]; rfl }
    have he : a = c := by
      apply b.ext
      intro i
      let u := (Chevalley.nilradicalEquiv H Δ).symm (negativeRootBasis H Δ i)
      let z := positiveGenerator H Δ i
      let aᵢ := EnvelopingHomogeneous.generator (K := K) (L := bPos H Δ) Y.obj z
      let bᵢ := EnvelopingHomogeneous.generator (K := K) (L := bPos H Δ) D z
      let cᵢ := EnvelopingHomogeneous.generator (K := K) (L := bPos H Δ) (Q).obj z
      have hF : F.comp aᵢ = bᵢ.comp F := by
        apply LinearMap.ext
        exact fieldMap_iota H Δ f u
      have hp (χ : Hᵇ →ₗ[K] K) : (π (positiveGeneratorWeight H Δ i+χ)).comp bᵢ = cᵢ.comp (π χ) := by
        apply LinearMap.ext
        exact chooseWeight_generator H Δ μ i χ
      change s.comp aᵢ = cᵢ.comp s
      exact select_intertwines Y.property π 0 (positiveGeneratorWeight H Δ i) F aᵢ bᵢ cᵢ
        (generator_shifts H Δ Y i) hF hp
    exact LinearMap.congr_fun (LinearMap.congr_fun he x) y

theorem selectBorel_apply (Y : W) (f : (P).obj Y.obj →ₗ[U₊] (P).obj D)
    (χ : Hᵇ →ₗ[K] K) (y : LieModule.weightSpace Y.obj χ) :
    selectBorel H Δ μ Y f y.val = chooseWeight H Δ μ χ (fieldMap H Δ f y.val) := by
  change select Y.property (chooseWeight H Δ μ) (0 : Hᵇ →ₗ[K] K) (fieldMap H Δ f) y.val = _
  rw [select_apply_weight,zero_add]

/-- The restricted dual of a Verma is injective in the actual relative Borel category. -/
theorem restricted_injective : Injective (restricted H Δ μ) where
  factors := by
    intro X Y g i hi
    let J := RelativeWeightModules.inclusion K (bPos H Δ) (cartan H Δ)
    let I := (P).map (J.map i)
    let G := (P).map (g.hom ≫ inclusion H Δ μ)
    letI : Mono (J.map i) := J.map_mono i
    letI : Mono I := (P).map_mono (J.map i)
    letI : Injective ((P).obj D) :=
      (Verma.FullDualCoinduced.positiveFullDual_injective H Δ μ).of_iso (positiveFullIso H Δ μ).symm
    obtain ⟨f,hf⟩ := Injective.factors G I
    let F : Y ⟶ Q := ObjectProperty.homMk (ModuleCat.ofHom (X := Y.obj) (Y := (Q).obj)
      (selectBorel H Δ μ Y f.hom))
    refine ⟨F,?_⟩
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.restrictScalars_injective K
    apply linearMap_ext_weight X.property
    intro χ x
    have hy : i.hom.hom x.val ∈ LieModule.weightSpace Y.obj χ :=
      map_weightSpace_le ((envelopingLinearMapToLie i.hom.hom).restrictLie (cartan H Δ)) χ
        (LieSubmodule.mem_map_of_mem x.property)
    let y : LieModule.weightSpace Y.obj χ := ⟨i.hom.hom x.val,hy⟩
    have hz : g.hom.hom x.val ∈ LieModule.weightSpace (Q).obj χ :=
      map_weightSpace_le ((envelopingLinearMapToLie g.hom.hom).restrictLie (cartan H Δ)) χ
        (LieSubmodule.mem_map_of_mem x.property)
    change selectBorel H Δ μ Y f.hom y.val = g.hom.hom x.val
    rw [selectBorel_apply]
    have he := congrArg (fun a => a.hom ((positiveScalars H Δ X.obj).symm x.val)) hf
    change fieldMap H Δ f.hom y.val = (inclusion H Δ μ).hom (g.hom.hom x.val) at he
    exact (congrArg (fun a : D => chooseWeight H Δ μ χ a) he).trans
      (chooseWeight_fixed H Δ μ χ ⟨g.hom.hom x.val,hz⟩)

end BGG.RelativeBorelDual