import BGG.Verma.FullDualCoinduced
import BGG.Weight.FullDualWeightProjection
import BGG.CategoryO.RestrictedDualClosure
import BGG.CategoryO.ProjectiveTensor
import BGG.Lie.CEFreeSignedComparison

/-! The full and restricted dual Verma coefficients for the positive free CE complex. -/

noncomputable section

namespace BGG.Verma.DualCochainCoefficients

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CEAugmentation CEFreeCohomology WeightHomogeneous
open scoped ModuleCat.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.lieRingModule Verma.lieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "U₊" => UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "V" => Verma.Space H Δ μ
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "θ" => Chevalley.nilradicalEquiv H Δ
local notation "D" => Module.Dual K V

local instance transposeRing : LieRingModule L D := (τ).dualLieRingModule
local instance transposeLie : LieModule K L D := (τ).dualLieModule

/-- The actual restricted transpose dual of the Verma. -/
abbrev Restricted := (τ).weightDualSubmodule (M := V) H (adjoint_weightSemisimple H)

local notation "Q" => Restricted H Δ μ
local notation "inc" => PBW.envelopingMap (LieSubalgebra.incl (nPos H Δ))

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

local instance fullAmbient : Module U D := (τ).dualEnvelopingModule
local instance restrictedAmbient : Module U Q := (τ).weightDualEnvelopingModule H (adjoint_weightSemisimple H)

/-- The positive action on the full dual is the actual restriction of the ambient transpose. -/
local instance fullPositive : Module U₊ D := Module.compHom D (inc).toRingHom

/-- The positive action on the restricted dual is the actual restriction of its ambient action. -/
local instance restrictedPositive : Module U₊ Q := Module.compHom Q (inc).toRingHom

local instance fullPositiveTower : IsScalarTower K U₊ D := by
  apply IsScalarTower.of_algebraMap_smul
  intro r f
  change (inc) (algebraMap K U₊ r) • f = r • f
  letI : IsScalarTower K U D := envelopingModule_isScalarTower (LieModule.toEnd K L D)
  rw [AlgHom.commutes,algebraMap_smul]

local instance restrictedPositiveTower : IsScalarTower K U₊ Q := by
  apply IsScalarTower.of_algebraMap_smul
  intro r f
  change (inc) (algebraMap K U₊ r) • f = r • f
  letI : IsScalarTower K U Q := envelopingModule_isScalarTower (LieModule.toEnd K L Q)
  rw [AlgHom.commutes,algebraMap_smul]

local instance fullPositiveComm : SMulCommClass U₊ K D where
  smul_comm a r f := by
    rw [← algebraMap_smul U₊ r f,← algebraMap_smul U₊ r (a • f),← mul_smul,← mul_smul,
      Algebra.commutes r a]

local instance restrictedPositiveComm : SMulCommClass U₊ K Q where
  smul_comm a r f := by
    rw [← algebraMap_smul U₊ r f,← algebraMap_smul U₊ r (a • f),← mul_smul,← mul_smul,
      Algebra.commutes r a]

theorem full_iota (x : nPos H Δ) (f : D) :
    UniversalEnvelopingAlgebra.ι K x • f = ⁅(x : L),f⁆ := by
  change (inc) (UniversalEnvelopingAlgebra.ι K x) • f = _
  rw [PBW.envelopingMap_iota]
  exact envelopingModule_ι_smul (LieModule.toEnd K L D) (x : L) f

theorem restricted_iota (x : nPos H Δ) (f : Q) :
    UniversalEnvelopingAlgebra.ι K x • f = ⁅(x : L),f⁆ := by
  change (inc) (UniversalEnvelopingAlgebra.ι K x) • f = _
  rw [PBW.envelopingMap_iota]
  exact envelopingModule_ι_smul (LieModule.toEnd K L Q) (x : L) f

/-- Forgetting finite weight support is a positive-enveloping module map. -/
def inclusion : Q →ₗ[U₊] D :=
  envelopingMapOfIota (Q).incl.toLinearMap (by
    intro x f
    rw [restricted_iota,full_iota]
    rfl)

theorem inclusion_injective : Function.Injective (inclusion H Δ μ) := Subtype.val_injective

/-- For the weight chart on negative chains, the selected dual coefficient has the
opposite ordinary weight in the original positive coefficients. -/
def projection (χ : H →ₗ[K] K) : D →ₗ[K] Q :=
  (τ).restrictedProjection H (Chevalley.rootAntiInvolution_cartan H Δ)
    (Verma.weightSemisimple H Δ μ) (adjoint_weightSemisimple H) (-χ)

/-- A positive generator corresponding to a negative basis root shifts the selected
components by the negative root parameter of the chain chart. -/
theorem projection_generator (i : Fin (Module.finrank K (nNeg H Δ))) (χ : H →ₗ[K] K) (f : D) :
    let x := (θ).symm (negativeRootBasis H Δ i)
    projection H Δ μ (negativeRootWeight H Δ i+χ) (UniversalEnvelopingAlgebra.ι K x • f) =
      UniversalEnvelopingAlgebra.ι K x • projection H Δ μ χ f := by
  let x := (θ).symm (negativeRootBasis H Δ i)
  let β := negativeRootWeight H Δ i
  have ht : (τ).toLinearMap (x : L) = -((negativeRootBasis H Δ i : nNeg H Δ) : L) := by
    change (τ).toLinearMap (((θ).symm (negativeRootBasis H Δ i)).val) = _
    rw [Chevalley.nilradicalEquiv_symm_apply,map_neg,(τ).involutive]
  have hs : Shifts (-(-β)) (LieModule.toEnd K L V ((τ).toLinearMap (x : L))) := by
    rw [neg_neg,ht]
    intro γ v
    rw [LieModule.mem_weightSpace]
    intro h
    let a : L := (negativeRootBasis H Δ i : nNeg H Δ)
    have ha : ⁅(h : L),-a⁆ = β h • (-a) := by
      rw [lie_neg,lie_negativeRootBasis,smul_neg]
    have hv : ⁅(h : L),v.val⁆ = γ h • v.val := (LieModule.mem_weightSpace γ v.val).mp v.property h
    change ⁅(h : L),⁅-a,v.val⁆⁆ = (β+γ) h • ⁅-a,v.val⁆
    rw [leibniz_lie,ha,hv,smul_lie,lie_smul,LinearMap.add_apply,add_smul]
  change projection H Δ μ (β+χ) (UniversalEnvelopingAlgebra.ι K x • f) =
    UniversalEnvelopingAlgebra.ι K x • projection H Δ μ χ f
  rw [full_iota,restricted_iota]
  unfold projection
  rw [neg_add]
  exact (τ).restrictedProjection_lie H (Chevalley.rootAntiInvolution_cartan H Δ)
    (Verma.weightSemisimple H Δ μ) (adjoint_weightSemisimple H) (-β) (-χ) (x : L) f hs

/-- In the raw coefficient realization, the full positive dual is an injective object. -/
theorem injective_full : Injective (ModuleCat.of U₊ D) := by
  exact FullDualCoinduced.positiveFullDual_injective H Δ μ

end BGG.Verma.DualCochainCoefficients