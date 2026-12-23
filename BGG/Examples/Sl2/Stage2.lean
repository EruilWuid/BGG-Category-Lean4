import BGG.Examples.Sl2.ExactSequence
import BGG.Examples.Sl2.FiniteRepresentation
import BGG.Examples.Sl2.QuotientWeights
import BGG.Enveloping.Restriction

noncomputable section
namespace BGG.Sl2.Verma
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The canonical Lie action on the enveloping-algebra relation quotient. -/
instance deltaLieRingModule (μ : ℂ) : LieRingModule Algebra (Delta μ) :=
  LieRingModule.compLieHom (Delta μ) (BGG.restrictEnveloping (k := ℂ) (g := Algebra) (M := Delta μ))

instance deltaLieModule (μ : ℂ) : LieModule ℂ Algebra (Delta μ) :=
  LieModule.compLieHom (Delta μ) (BGG.restrictEnveloping (k := ℂ) (g := Algebra) (M := Delta μ))

@[simp] theorem delta_lie_apply (μ : ℂ) (x : Algebra) (q : Delta μ) :
    ⁅x, q⁆ = ι x • q := rfl

def inclusionHom (m : ℕ) : Delta (-(m : ℂ) - 2) →ₗ⁅ℂ,Algebra⁆ Delta (m : ℂ) where
  toLinearMap := inclusion m
  map_lie' := inclusion_ι_smul m _ _

theorem projection_ι_smul (m : ℕ) (x : Algebra) (q : Delta (m : ℂ)) :
    projection m (ι x • q) = finiteRepresentation m x (projection m q) := by
  simp only [projection_apply, quotientEquiv_ι_smul, truncate_representation]

def projectionHom (m : ℕ) : Delta (m : ℂ) →ₗ⁅ℂ,Algebra⁆ FiniteSpace m where
  toLinearMap := projection m
  map_lie' := projection_ι_smul m _ _

/-- The complete rank-one pilot: the displayed Lie-module maps form a short exact
sequence, and its last term is irreducible of dimension m+1. -/
theorem verma_short_exact (m : ℕ) :
    Function.Injective (inclusionHom m) ∧
    LinearMap.range (inclusionHom m).toLinearMap =
      LinearMap.ker (projectionHom m).toLinearMap ∧
    Function.Surjective (projectionHom m) ∧
    LieModule.IsIrreducible ℂ Algebra (FiniteSpace m) ∧
    Module.finrank ℂ (FiniteSpace m) = m + 1 :=
  ⟨inclusion_injective m, range_inclusion_eq_ker_projection m,
    projection_surjective m, finite_irreducible m, finiteSpace_finrank m⟩

end BGG.Sl2.Verma

