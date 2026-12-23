import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.Submodule

/-! Actual weight spaces of a module with an eigenbasis. -/
noncomputable section
namespace BGG.Lie.WeightBasisFiber
open Module
open scoped Classical
variable {K L M I : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  (b : Basis I K M) (χ : I → L → K)
  (hb : ∀ x i, ⁅x, b i⁆ = χ i x • b i)
include b hb

/-- The Lie action is diagonal in the actual basis coordinates. -/
theorem coord_lie (x : L) (m : M) (i : I) :
    b.coord i ⁅x, m⁆ = χ i x * b.coord i m := by
  classical
  have h : (b.coord i).comp (LieModule.toEnd K L M x) = χ i x • b.coord i := by
    apply b.ext
    intro j
    by_cases hj : j = i
    · subst j
      simp [hb, Basis.coord_apply]
    · simp [hb, Basis.coord_apply, hj, Ne.symm hj]
  exact LinearMap.congr_fun h m

/-- A nonzero coordinate of a weight vector can occur only at the same weight. -/
theorem weight_eq_of_coord_ne_zero (lam : L → K) (m : M)
    (hm : m ∈ LieModule.weightSpace M lam) (i : I) (hi : b.coord i m ≠ 0) : χ i = lam := by
  funext x
  have h := congrArg (b.coord i) ((LieModule.mem_weightSpace lam m).mp hm x)
  rw [coord_lie b χ hb, map_smul] at h
  exact mul_right_cancel₀ hi h

/-- The actual weight space is spanned by precisely the matching basis vectors. -/
theorem weightSpace_eq_span (lam : L → K) :
    (LieModule.weightSpace M lam).toSubmodule =
      Submodule.span K (b '' {i | χ i = lam}) := by
  apply le_antisymm
  · intro m hm
    apply b.mem_span_image.mpr
    intro i hi
    apply weight_eq_of_coord_ne_zero b χ hb lam m hm i
    exact Finsupp.mem_support_iff.mp hi
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change b i ∈ LieModule.weightSpace M lam
    rw [LieModule.mem_weightSpace]
    intro x
    rw [hb x i, hi]

/-- A range formulation suitable for the basis indexed by the weight fiber. -/
theorem weightSpace_eq_span_range (lam : L → K) :
    (LieModule.weightSpace M lam).toSubmodule =
      Submodule.span K (Set.range (fun i : {i // χ i = lam} => b i.val)) := by
  rw [weightSpace_eq_span b χ hb]
  congr 1
  ext m
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, i.property, rfl⟩

/-- Restrict the original eigenbasis to a genuine basis of its actual weight space. -/
def weightBasis (lam : L → K) : Basis {i // χ i = lam} K (LieModule.weightSpace M lam) :=
  (Basis.span (b.linearIndependent.comp (fun i : {i // χ i = lam} => i.val)
    Subtype.val_injective)).map
      (LinearEquiv.ofEq _ _ (weightSpace_eq_span_range b χ hb lam).symm)

/-- Weight-space dimension equals the cardinality of the matching basis fiber. -/
theorem finrank_weightSpace [Fintype I] (lam : L → K) :
    Module.finrank K (LieModule.weightSpace M lam) = Fintype.card {i // χ i = lam} := by
  classical
  exact Module.finrank_eq_card_basis (weightBasis b χ hb lam)

end BGG.Lie.WeightBasisFiber


