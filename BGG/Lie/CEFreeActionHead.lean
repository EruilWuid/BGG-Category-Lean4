import BGG.Lie.CEFreeBracketInsertion

noncomputable section
namespace BGG.CEAugmentation
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ι" => (UniversalEnvelopingAlgebra.ι K : L →ₗ⁅K⁆ U)

@[simp] theorem wedgePrepend_wedge (n : ℕ) (x : L) (v : Fin n → L) :
    wedgePrepend n x (exteriorPower.ιMulti K n v) =
      exteriorPower.ιMulti K (n+1) (Matrix.vecCons x v) := by
  simp [wedgePrepend]

/-- Inserting a head gives one new coefficient term and changes the sign of all tail terms. -/
theorem freeActionWedge_insert (n : ℕ) (x : L) (v : Fin (n+1) → L) :
    freeActionWedge (n+1) (exteriorPower.ιMulti K (n+2) (Matrix.vecCons x v)) =
      ι x ⊗ₜ[K] exteriorPower.ιMulti K (n+1) v -
        (TensorProduct.map LinearMap.id (wedgePrepend n x))
          (freeActionWedge n (exteriorPower.ιMulti K (n+1) v)) := by
  rw [freeActionWedge_ιMulti, freeActionWedge_ιMulti, Fin.sum_univ_succ, map_sum,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  have ht : Fin.tail (Matrix.vecCons x v) = v := by funext j; rfl
  congr 1
  · simp [Fin.removeNth_zero, ht]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul, Matrix.cons_val_succ,
      removeNth_succ_vecCons, map_zsmul, TensorProduct.map_tmul, LinearMap.id_apply,
      wedgePrepend_wedge]

end BGG.CEAugmentation
