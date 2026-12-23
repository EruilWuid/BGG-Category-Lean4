import BGG.CategoryO.RelativeBorelPositiveCochains
import BGG.Weight.HomWeightDecomposition

/-! The ordinary Cartan action on positive CE cochains and its homogeneous subcomplexes. -/

noncomputable section

namespace BGG.RelativeBorelCECartan

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular RelativeBorel
open RelativeBorelPositiveCochains CEFreeCohomology CEFreeSignedComparison
open scoped ModuleCat.Algebra TensorProduct Classical BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule
attribute [local instance] CENegativeCartan.nilradicalLieRing CENegativeCartan.nilradicalLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "Hᵇ" => cartan H Δ
local notation "Uᵇ" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "W" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)
local notation "P" => RelativeBorelDual.positiveRestriction H Δ
local notation "θ" => Chevalley.nilradicalEquiv H Δ
local notation "E" => cartanEquiv H Δ
local notation "A" n => (⋀[K]^n (nPos H Δ))
local notation "Idx" n => Set.powersetCard (Fin (Module.finrank K (nNeg H Δ))) n

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local instance positiveRing : LieRingModule H (nPos H Δ) :=
  inferInstanceAs (LieRingModule H (generatorBasis H Δ).borelUpper)

local instance positiveLie : LieModule K H (nPos H Δ) :=
  inferInstanceAs (LieModule K H (generatorBasis H Δ).borelUpper)

local instance relativeExteriorRing : LieRingModule Hᵇ (nPos H Δ) :=
  LieRingModule.compLieHom (nPos H Δ) (E).symm.toLieHom

local instance relativeExteriorLie : LieModule K Hᵇ (nPos H Δ) :=
  LieModule.compLieHom (nPos H Δ) (E).symm.toLieHom

local instance coefficientRing (X : ModuleCat.{u} Uᵇ) : LieRingModule Hᵇ ((P).obj X) := by
  change LieRingModule Hᵇ X
  infer_instance

local instance coefficientLie (X : ModuleCat.{u} Uᵇ) : LieModule K Hᵇ ((P).obj X) where
  smul_lie r h v := by
    let e := RelativeBorelDual.positiveScalars H Δ X
    apply e.injective
    change ⁅r • h,e v⁆ = e (r • ⁅h,v⁆)
    rw [e.map_smul]
    exact smul_lie r h (e v)
  lie_smul r h v := by
    let e := RelativeBorelDual.positiveScalars H Δ X
    apply e.injective
    change ⁅h,e (r • v)⁆ = e (r • ⁅h,v⁆)
    rw [e.map_smul,e.map_smul]
    exact lie_smul r h (e v)

/-- Ordinary positive cochains with their actual adjoint Cartan action on linear maps. -/
abbrev Cochains (n : ℕ) (X : W) := (A n) →ₗ[K] (P).obj X.obj

/-- The ordinary Cartan weight of a positive exterior basis vector. -/
def positiveWeight (n : ℕ) (i : Idx n) : Hᵇ →ₗ[K] K :=
  restrictWeight H Δ (-(Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ n i))

/-- The signed transpose transports the actual exterior Cartan weights with opposite sign. -/
theorem positiveBasis_weight (n : ℕ) (i : Idx n) :
    positiveBasis H Δ n i ∈ LieModule.weightSpace (A n) (positiveWeight H Δ n i) := by
  rw [LieModule.mem_weightSpace]
  intro t
  let h := (E).symm t
  let w := positiveBasis H Δ n i
  let b := negativeRootBasis H Δ
  let e := exteriorEquiv H Δ n
  let a := nilradicalOperator H Δ h
  let c := CENegativeCartan.nilradicalOperator H Δ h
  have he : e w = b.exteriorPower n i := by
    change e (e.symm (b.exteriorPower n i)) = _
    exact e.apply_symm_apply _
  have hbr (j) : ⁅h,b j⁆ = negativeRootWeight H Δ j h • b j :=
    Subtype.ext (lie_negativeRootBasis H Δ h j)
  have hn : ExteriorPowerAction.induced n c (b.exteriorPower n i) =
      Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ n i h • b.exteriorPower n i := by
    change ⁅h,b.exteriorPower n i⁆ = _
    simpa only [Verma.DualCochainFiniteSupport.exteriorBasisWeight,LinearMap.sum_apply] using
      ExteriorPowerAction.lie_exteriorBasis b n h (fun j => negativeRootWeight H Δ j h) hbr i
  have hmap : (θ).toLinearMap.comp a = (-c).comp (θ).toLinearMap := by
    apply LinearMap.ext
    exact signed_operator H Δ h
  have hnatural := LinearMap.congr_fun
    (CENegativeCartan.exterior_induced_natural n (θ).toLinearMap a (-c) hmap) w
  change e (ExteriorPowerAction.induced n a w) = ExteriorPowerAction.induced n (-c) (e w) at hnatural
  have hneg : ExteriorPowerAction.induced n (-c) = -ExteriorPowerAction.induced n c := by
    have h₁ : (-1 : K) • c = -c := by
      apply LinearMap.ext
      intro z
      change (-1 : K) • c z = -(c z)
      exact neg_one_smul K (c z)
    have h₂ : (-1 : K) • ExteriorPowerAction.induced n c =
        -ExteriorPowerAction.induced n c := by
      apply LinearMap.ext
      intro z
      change (-1 : K) • ExteriorPowerAction.induced n c z = -(ExteriorPowerAction.induced n c z)
      exact neg_one_smul K (ExteriorPowerAction.induced n c z)
    have hs := ExteriorPowerAction.induced_smul n (-1 : K) c
    rwa [h₁,h₂] at hs
  apply e.injective
  change e (ExteriorPowerAction.induced n a w) =
    e ((-(Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ n i)) h • w)
  rw [hnatural,hneg,LinearMap.neg_apply,he,hn,e.map_smul,he,LinearMap.neg_apply,neg_smul]

/-- Cartan semisimplicity survives the underlying positive restriction. -/
theorem coefficient_semisimple (X : W) : WeightSemisimple K Hᵇ ((P).obj X.obj) := by
  let e := RelativeBorelDual.positiveScalars H Δ X.obj
  let f : X.obj →ₗ⁅K,Hᵇ⁆ (P).obj X.obj :=
    { __ := e.symm.toLinearMap
      map_lie' := rfl }
  exact X.property.of_surjective f e.symm.surjective

/-- Each ordinary cochain space is a direct sum of its actual Cartan weight spaces. -/
theorem cochains_semisimple (n : ℕ) (X : W) : WeightSemisimple K Hᵇ (Cochains H Δ n X) :=
  WeightHom.weightSemisimple (positiveBasis H Δ n) (positiveWeight H Δ n)
    (positiveBasis_weight H Δ n) (coefficient_semisimple H Δ X)

/-- The actual Cartan weight condition is the relative cochain's basis-value condition. -/
theorem weighted_eq_weightSpace (μ : H →ₗ[K] K) (n : ℕ) (X : W) :
    weighted H Δ μ n X =
      (LieModule.weightSpace (Cochains H Δ n X) (restrictWeight H Δ μ)).toSubmodule := by
  ext f
  let e := RelativeBorelDual.positiveScalars H Δ X.obj
  constructor
  · intro hf
    rw [LieSubmodule.mem_toSubmodule,LieModule.mem_weightSpace]
    intro t
    apply (positiveBasis H Δ n).ext
    intro i
    let w := positiveBasis H Δ n i
    let β := Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ n i
    let h := (E).symm t
    have hv := (LieModule.mem_weightSpace (restrictWeight H Δ (μ-β)) (e (f w))).mp (hf i) t
    have hp : ⁅t,f w⁆ = (restrictWeight H Δ (μ-β)) t • f w := by
      apply e.injective
      rw [map_smul]
      exact hv
    have he := (LieModule.mem_weightSpace (positiveWeight H Δ n i) w).mp
      (positiveBasis_weight H Δ n i) t
    change ⁅t,f⁆ w = restrictWeight H Δ μ t • f w
    rw [LieHom.lie_apply,he,map_smul,hp]
    change (μ-β) h • f w - (-β) h • f w = μ h • f w
    rw [LinearMap.sub_apply,LinearMap.neg_apply,sub_smul,neg_smul,sub_neg_eq_add,sub_add_cancel]
  · intro hf i
    let w := positiveBasis H Δ n i
    let β := Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ n i
    rw [LieModule.mem_weightSpace]
    intro t
    let h := (E).symm t
    have hv := LinearMap.congr_fun
      ((LieModule.mem_weightSpace (restrictWeight H Δ μ) f).mp hf t) w
    have hw := (LieModule.mem_weightSpace (positiveWeight H Δ n i) w).mp
      (positiveBasis_weight H Δ n i) t
    rw [LieHom.lie_apply,hw,map_smul,LinearMap.smul_apply] at hv
    change ⁅t,f w⁆ - (-β) h • f w = μ h • f w at hv
    have he : ⁅t,f w⁆ = (μ-β) h • f w := by
      rw [sub_eq_iff_eq_add,LinearMap.neg_apply,neg_smul] at hv
      rw [LinearMap.sub_apply,sub_smul,sub_eq_add_neg]
      exact hv
    have hg := congrArg e he
    rw [e.map_smul] at hg
    exact hg

/-- The ordinary coboundary preserves every Cartan weight, by the relative cochain comparison. -/
theorem coboundary_weight (n : ℕ) (X : W) (χ : Hᵇ →ₗ[K] K) (f : Cochains H Δ n X)
    (hf : f ∈ LieModule.weightSpace (Cochains H Δ n X) χ) :
    coboundary n f ∈ LieModule.weightSpace (Cochains H Δ (n+1) X) χ := by
  let μ := χ.comp (E).toLinearMap
  have hχ : restrictWeight H Δ μ = χ := by
    apply LinearMap.ext
    intro t
    change χ ((E) ((E).symm t)) = χ t
    rw [(E).apply_symm_apply]
  have hf' : f ∈ weighted H Δ μ n X := by
    rw [weighted_eq_weightSpace,hχ]
    exact hf
  let e := ordinaryEquiv H Δ μ n X
  let g := e.symm ⟨f,hf'⟩
  have hg : ordinary H Δ μ n X g = f :=
    congrArg Subtype.val (e.apply_symm_apply ⟨f,hf'⟩)
  have hd : ordinary H Δ μ (n+1) X (RelativeBorelFreeCE.boundary H Δ μ n ≫ g) ∈
      weighted H Δ μ (n+1) X :=
    (ordinaryEquiv H Δ μ (n+1) X (RelativeBorelFreeCE.boundary H Δ μ n ≫ g)).property
  rw [ordinary_boundary,hg,weighted_eq_weightSpace,hχ] at hd
  exact hd

/-- The natural Cartan action is an action on the ordinary CE cochain complex. -/
def coboundaryLie (n : ℕ) (X : W) : Cochains H Δ n X →ₗ⁅K,Hᵇ⁆ Cochains H Δ (n+1) X where
  toLinearMap := coboundary n
  map_lie' := by
    intro h f
    let a := LieModule.toEnd K Hᵇ (Cochains H Δ n X) h
    let b := LieModule.toEnd K Hᵇ (Cochains H Δ (n+1) X) h
    let d : Cochains H Δ n X →ₗ[K] Cochains H Δ (n+1) X := coboundary n
    have he : d.comp a = b.comp d := by
      apply linearMap_ext_weight (cochains_semisimple H Δ n X)
      intro χ u
      have hu := (LieModule.mem_weightSpace χ u.val).mp u.property h
      have hv := (LieModule.mem_weightSpace χ (d u.val)).mp
        (coboundary_weight H Δ n X χ u.val u.property) h
      change d (⁅h,u.val⁆) = ⁅h,d u.val⁆
      rw [hu,map_smul,hv]
    exact LinearMap.congr_fun he f

end BGG.RelativeBorelCECartan
