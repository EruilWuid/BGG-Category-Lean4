import BGG.CategoryO.RelativeBorelDual
import BGG.CategoryO.RelativeBorelNegativeAction

/-! Ordinary Cartan components and root shifts for the dual Borel coefficients. -/

noncomputable section

namespace BGG.RelativeBorelDual

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular RelativeBorel WeightHomogeneous
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.lieRingModule Verma.lieModule
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule
attribute [local instance] Verma.DualCochainCoefficients.transposeRing Verma.DualCochainCoefficients.transposeLie
  Verma.DualCochainCoefficients.fullPositive Verma.DualCochainCoefficients.restrictedPositive
  Verma.DualCochainCoefficients.fullPositiveTower Verma.DualCochainCoefficients.restrictedPositiveTower
  Verma.DualCochainCoefficients.fullPositiveComm Verma.DualCochainCoefficients.restrictedPositiveComm

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "Hᵇ" => cartan H Δ
local notation "V" => Verma.Space H Δ μ
local notation "D" => Module.Dual K V
local notation "Q" => Verma.DualCochainCoefficients.Restricted H Δ μ
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "θ" => Chevalley.nilradicalEquiv H Δ
local notation "E" => cartanEquiv H Δ
local notation "W" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- Select one ordinary weight component into the restricted Borel dual. -/
def chooseWeight (χ : Hᵇ →ₗ[K] K) : full H Δ μ →ₗ[K] (restricted H Δ μ).obj :=
  (restrictedScalars H Δ μ).symm.toLinearMap.comp
    ((Verma.DualCochainCoefficients.projection H Δ μ (-(χ.comp (E).toLinearMap))).comp
      (fullScalars H Δ μ).toLinearMap)

theorem chooseWeight_weight (χ : Hᵇ →ₗ[K] K) (f : full H Δ μ) :
    chooseWeight H Δ μ χ f ∈ LieModule.weightSpace (restricted H Δ μ).obj χ := by
  let ξ := χ.comp (E).toLinearMap
  let r := restrictedScalars H Δ μ
  let q := (τ).restrictedProjection H (Chevalley.rootAntiInvolution_cartan H Δ)
    (Verma.weightSemisimple H Δ μ) (adjoint_weightSemisimple H) ξ (fullScalars H Δ μ f)
  have he : r (chooseWeight H Δ μ χ f) = q := by
    unfold chooseWeight Verma.DualCochainCoefficients.projection
    rw [LinearMap.comp_apply,LinearMap.comp_apply,neg_neg]
    exact r.apply_symm_apply q
  have hq : q.val ∈ LieModule.weightSpace D ξ :=
    (τ).restrictedProjection_weight H (Chevalley.rootAntiInvolution_cartan H Δ)
      (Verma.weightSemisimple H Δ μ) (adjoint_weightSemisimple H) ξ (fullScalars H Δ μ f)
  rw [LieModule.mem_weightSpace]
  intro t
  apply r.injective
  change r (UniversalEnvelopingAlgebra.ι K t.val • chooseWeight H Δ μ χ f) = r (χ t • chooseWeight H Δ μ χ f)
  rw [restrictedScalars_iota,map_smul,he]
  apply Subtype.ext
  have hw := (LieModule.mem_weightSpace ξ q.val).mp hq ((E).symm t)
  change ⁅(t.val : L),q.val⁆ = χ ((E) ((E).symm t)) • q.val at hw
  rw [(E).apply_symm_apply] at hw
  exact hw

/-- Selecting the weight of a homogeneous restricted vector leaves it unchanged. -/
theorem chooseWeight_fixed (χ : Hᵇ →ₗ[K] K) (f : LieModule.weightSpace (restricted H Δ μ).obj χ) :
    chooseWeight H Δ μ χ ((inclusion H Δ μ).hom f.val) = f.val := by
  let r := restrictedScalars H Δ μ
  let ξ := χ.comp (E).toLinearMap
  let q := r f.val
  have hq : q.val ∈ LieModule.weightSpace D ξ := by
    rw [LieModule.mem_weightSpace]
    intro h
    have hh := (LieModule.mem_weightSpace χ f.val).mp f.property ((E) h)
    change UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h) • f.val = χ ((E) h) • f.val at hh
    have hh' := congrArg r hh
    rw [restrictedScalars_iota,map_smul] at hh'
    exact congrArg Subtype.val hh'
  have he : fullScalars H Δ μ ((inclusion H Δ μ).hom f.val) = q.val :=
    (fullScalars H Δ μ).apply_symm_apply _
  apply r.injective
  unfold chooseWeight Verma.DualCochainCoefficients.projection
  rw [LinearMap.comp_apply,LinearMap.comp_apply,neg_neg]
  change r (r.symm ((τ).restrictedProjection H (Chevalley.rootAntiInvolution_cartan H Δ)
    (Verma.weightSemisimple H Δ μ) (adjoint_weightSemisimple H) ξ
    (fullScalars H Δ μ ((inclusion H Δ μ).hom f.val)))) = q
  rw [r.apply_symm_apply,he]
  apply Subtype.ext
  exact (τ).restrictedProjection_of_weight H (Chevalley.rootAntiInvolution_cartan H Δ)
    (Verma.weightSemisimple H Δ μ) (adjoint_weightSemisimple H) ξ q.val hq

/-- A positive basis generator in the Borel, indexed by the negative root chart. -/
def positiveGenerator (i : Fin (Module.finrank K (nNeg H Δ))) : bPos H Δ :=
  BorelFlag.positiveInclusion H Δ ((θ).symm (negativeRootBasis H Δ i))

/-- Its ordinary Borel Cartan weight is the opposite of the negative chart root. -/
def positiveGeneratorWeight (i : Fin (Module.finrank K (nNeg H Δ))) : Hᵇ →ₗ[K] K :=
  restrictWeight H Δ (-negativeRootWeight H Δ i)

theorem positiveGenerator_lie (i : Fin (Module.finrank K (nNeg H Δ))) (t : Hᵇ) :
    ⁅t.val,positiveGenerator H Δ i⁆ =
      positiveGeneratorWeight H Δ i t • positiveGenerator H Δ i := by
  let h := (E).symm t
  let y := negativeRootBasis H Δ i
  let x := (θ).symm y
  have he : nilradicalOperator H Δ h x = (-(negativeRootWeight H Δ i)) h • x := by
    apply (θ).injective
    change (θ) (nilradicalOperator H Δ h x) = (θ) ((-(negativeRootWeight H Δ i)) h • x)
    rw [signed_operator,map_smul,show (θ) x=y from (θ).apply_symm_apply y]
    have hy : CENegativeCartan.nilradicalOperator H Δ h y = negativeRootWeight H Δ i h • y :=
      Subtype.ext (lie_negativeRootBasis H Δ h i)
    rw [hy,LinearMap.neg_apply,neg_smul]
  change ⁅BorelFlag.cartanInclusion H Δ h,BorelFlag.positiveInclusion H Δ x⁆ =
    (-(negativeRootWeight H Δ i)) h • BorelFlag.positiveInclusion H Δ x
  rw [cartan_positive_lie,he,map_smul]

/-- The positive basic operator shifts every relative Borel weight module by its root. -/
theorem generator_shifts (Y : W) (i : Fin (Module.finrank K (nNeg H Δ))) :
    Shifts (positiveGeneratorWeight H Δ i)
      (EnvelopingHomogeneous.generator (K := K) (L := bPos H Δ) Y.obj (positiveGenerator H Δ i)) := by
  intro χ v
  rw [LieModule.mem_weightSpace]
  intro t
  let b := positiveGenerator H Δ i
  have hv : ⁅t.val,v.val⁆ = χ t • v.val :=
    (LieModule.mem_weightSpace χ v.val).mp v.property t
  change ⁅t.val,⁅b,v.val⁆⁆ = (positiveGeneratorWeight H Δ i+χ) t • ⁅b,v.val⁆
  rw [leibniz_lie,positiveGenerator_lie H Δ i t,hv,smul_lie,lie_smul,LinearMap.add_apply,add_smul]

/-- Projection to a relative weight component intertwines every positive basic operator with its shift. -/
theorem chooseWeight_generator (i : Fin (Module.finrank K (nNeg H Δ)))
    (χ : Hᵇ →ₗ[K] K) (f : full H Δ μ) :
    chooseWeight H Δ μ (positiveGeneratorWeight H Δ i+χ)
      (UniversalEnvelopingAlgebra.ι K (positiveGenerator H Δ i) • f) =
    UniversalEnvelopingAlgebra.ι K (positiveGenerator H Δ i) • chooseWeight H Δ μ χ f := by
  let β := negativeRootWeight H Δ i
  let ξ := χ.comp (E).toLinearMap
  let r := restrictedScalars H Δ μ
  let d := fullScalars H Δ μ
  let b := positiveGenerator H Δ i
  have hwt : -((positiveGeneratorWeight H Δ i+χ).comp (E).toLinearMap) = β+(-ξ) := by
    apply LinearMap.ext
    intro h
    change -((-β) ((E).symm ((E) h)) + χ ((E) h)) = β h + -χ ((E) h)
    rw [(E).symm_apply_apply,LinearMap.neg_apply,neg_add,neg_neg]
  apply r.injective
  have hproj (u : Hᵇ →ₗ[K] K) (z : full H Δ μ) :
      r (chooseWeight H Δ μ u z) =
      Verma.DualCochainCoefficients.projection H Δ μ (-(u.comp (E).toLinearMap)) (d z) :=
    r.apply_symm_apply _
  rw [hproj,restrictedScalars_iota,hproj,fullScalars_iota,hwt]
  have he := Verma.DualCochainCoefficients.projection_generator H Δ μ i (-ξ) (d f)
  dsimp only at he
  rw [Verma.DualCochainCoefficients.full_iota,Verma.DualCochainCoefficients.restricted_iota] at he
  exact he

end BGG.RelativeBorelDual