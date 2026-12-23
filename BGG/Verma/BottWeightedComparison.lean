import BGG.Verma.BottNegativeWeights
import BGG.Lie.CENegativeWeightedAugmentation
import BGG.Enveloping.TensorWeights

/-! Cartan-weight-preserving comparison between the actual BGG and tensored CE resolutions. -/

noncomputable section

namespace BGG.Verma.BottWeightedComparison

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open EnvelopingWeightedComplex
open scoped ModuleCat.Algebra
attribute [local instance] CEAugmentation.freeTrivialModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)

local notation "V" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "X" => (Functor.obj (BottNegativeResolution.restrictNegative H Δ)
  (ObjectProperty.FullSubcategory.obj (BottNegativeWeights.endpoint H Δ lam)) : ModuleCat V)
local notation "T" => ModuleCat.of V K
local notation "ceBasis" => Module.finBasis K (nNeg H Δ)
local notation "sourceWeights" => BottNegativeWeights.objectWeights H Δ (BottNegativeWeights.endpoint H Δ lam)
local notation "trivialWeights" => CENegativeCartan.trivialTerm H Δ
local notation "R" => BottNegativeExt.resolution H Δ lam hlam

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

/-- The actual tensor of the free negative CE resolution with the restricted simple endpoint. -/
def tensorResolution : ProjectiveResolution X := EnvelopingTensorResolution.ceResolution X ceBasis

/-- The tensored terms and differentials carry the induced compatible Cartan weights. -/
def tensorWeights : Weights (negativeRootBasis H Δ) (negativeRootWeight H Δ)
    (tensorResolution H Δ lam).complex :=
  EnvelopingTensorWeights.complex (sourceWeights) (CENegativeCartan.freeWeights H Δ)

private theorem unit_preserves :
    Preserves (EnvelopingTensorWeights.term (sourceWeights) (trivialWeights)) (sourceWeights)
      (EnvelopingTensorCohomology.tensorTrivialIso X).hom := by
  letI := (sourceWeights).lieRing
  letI := (sourceWeights).lie
  letI := (trivialWeights).lieRing
  apply EnvelopingTensorWeights.preserves_of_tensorPure
  intro h x c
  rw [EnvelopingTensorWeights.lie_tensorPure (sourceWeights) (trivialWeights), map_add]
  rw [EnvelopingTensorCohomology.tensorTrivialIso_hom_tmul (K := K) (L := nNeg H Δ) X ⁅h,x⁆ c,
    EnvelopingTensorCohomology.tensorTrivialIso_hom_tmul (K := K) (L := nNeg H Δ) X x ⁅h,c⁆,
    EnvelopingTensorCohomology.tensorTrivialIso_hom_tmul (K := K) (L := nNeg H Δ) X x c,
    CENegativeCartan.trivialTerm_lie H Δ h c]
  change (c : K) • ⁅h,x⁆ + (0 : K) • x = ⁅h,(c : K) • x⁆
  rw [zero_smul, add_zero, lie_smul]

/-- The tensor augmentation preserves Cartan weights, including the right-unit comparison. -/
theorem tensor_augmentation_preserves : Preserves ((tensorWeights H Δ lam).term 0) (sourceWeights)
    ((tensorResolution H Δ lam).π.f 0) := by
  let Q := CEAugmentation.freeProjectiveResolution ceBasis
  let e := EnvelopingTensorCohomology.tensorTrivialIso (K := K) (L := nNeg H Δ) X
  change Preserves _ _ ((EnvelopingTensorResolution.mapResolution X Q e).π.f 0)
  rw [EnvelopingTensorResolution.mapResolution_π_zero]
  exact preserves_comp _ _ _ _ _
    (EnvelopingTensorWeights.map_preserves (sourceWeights) _ _ _
      (CENegativeCartan.augmentation_preserves H Δ ceBasis)) (unit_preserves H Δ lam)

/-- The restricted BGG and tensored CE resolutions admit a comparison preserving Cartan weights. -/
def comparison : HomotopyEquiv (R).complex (tensorResolution H Δ lam).complex :=
  EnvelopingWeightedComplex.homotopyEquiv R (tensorResolution H Δ lam) (BottNegativeWeights.weights H Δ lam hlam)
    (tensorWeights H Δ lam) (sourceWeights) (BottNegativeWeights.augmentation_preserves H Δ lam hlam)
    (tensor_augmentation_preserves H Δ lam)

theorem comparison_hom_preserves (n : ℕ) :
    Preserves ((BottNegativeWeights.weights H Δ lam hlam).term n) ((tensorWeights H Δ lam).term n)
      ((comparison H Δ lam hlam).hom.f n) := by
  apply EnvelopingWeightedComplex.chainPart_preserves

theorem comparison_inv_preserves (n : ℕ) :
    Preserves ((tensorWeights H Δ lam).term n) ((BottNegativeWeights.weights H Δ lam hlam).term n)
      ((comparison H Δ lam hlam).inv.f n) := by
  apply EnvelopingWeightedComplex.chainPart_preserves

end BGG.Verma.BottWeightedComparison
