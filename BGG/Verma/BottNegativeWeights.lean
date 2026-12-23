import BGG.Enveloping.NegativeRestrictionWeights
import BGG.Verma.BottNegativeExt

/-! Compatible Cartan weights on the actual restricted BGG projective resolution. -/

noncomputable section

namespace BGG.Verma.BottNegativeWeights

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance] NegativeRestrictionWeights.ambientLieRing NegativeRestrictionWeights.ambientLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "R" => BottNegativeExt.resolution H Δ lam hlam
local notation "F" => BottNegativeResolution.restrictNegative H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- The simple endpoint bundled with its actual category O property. -/
def endpoint : CategoryO.{u,u,u} K L H (nPos H Δ) :=
  ⟨ModuleCat.of U (SimpleQuotient H Δ lam),
    CategoryO.categoryOProperty_of_isInCategoryO H Δ (simpleQuotient_isInCategoryO H Δ lam)⟩

/-- Actual Cartan weight data for an object of category O restricted to the negative enveloping algebra. -/
def objectWeights (X : CategoryO.{u,u,u} K L H (nPos H Δ)) :
    EnvelopingWeightedComplex.Term (negativeRootBasis H Δ) (negativeRootWeight H Δ) ((F).obj X.obj) :=
  NegativeRestrictionWeights.term H Δ X.obj X.property.2.1

/-- The actual BGG projective resolution restricted to the negative part is a weighted complex. -/
def weights : EnvelopingWeightedComplex.Weights (negativeRootBasis H Δ) (negativeRootWeight H Δ)
    (R).complex where
  term n := objectWeights H Δ (WeakBGGCanonicalBiproduct.term H Δ lam n)
  differential i j := by
    by_cases h : i = j+1
    · subst i
      change EnvelopingWeightedComplex.Preserves _ _
        ((BottNegativeResolution.chain H Δ lam hlam).d (j+1) j)
      rw [BottNegativeExt.chain_d]
      let A := WeakBGGCanonicalBiproduct.term H Δ lam (j+1)
      let B := WeakBGGCanonicalBiproduct.term H Δ lam j
      exact NegativeRestrictionWeights.preserves H Δ A.property.2.1 B.property.2.1
        (WeakBGGCanonicalBiproduct.differential H Δ lam hlam j).hom
    · have hz : (R).complex.d i j = 0 :=
        (R).complex.shape i j (by simpa only [ComplexShape.down_Rel, eq_comm] using h)
      rw [hz]
      apply EnvelopingWeightedComplex.preserves_of_lie
      simp

/-- The actual BGG augmentation in degree zero preserves Cartan weights. -/
theorem augmentation_preserves :
    EnvelopingWeightedComplex.Preserves ((weights H Δ lam hlam).term 0)
      (objectWeights H Δ (endpoint H Δ lam)) ((R).π.f 0) := by
  have hf : (R).π.f 0 = BottNegativeResolution.augmentation H Δ lam hlam := by
    change (BottNegativeExt.resolutionMap H Δ lam hlam).f 0 = _
    rw [BottNegativeExt.resolutionMap, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
  rw [hf]
  let A := WeakBGGCanonicalBiproduct.term H Δ lam 0
  let B := endpoint H Δ lam
  exact NegativeRestrictionWeights.preserves H Δ A.property.2.1 B.property.2.1
    (ModuleCat.ofHom ((WeakBGGRegularResolution.augmentation H Δ lam).comp
      (BottNegativeResolution.splitUnderlying H Δ lam hlam 0).symm.toLinearMap))

end BGG.Verma.BottNegativeWeights
