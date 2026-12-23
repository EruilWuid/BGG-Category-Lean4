import BGG.Lie.CEFreeAlternatizedBracket
import Mathlib.Order.Interval.Finset.Fin

noncomputable section
namespace BGG.CEAugmentation
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Separate a triangle sum into pairs containing the head and pairs in the tail. -/
theorem sum_triangle_head {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin (n+1) → Fin (n+1) → M) :
    (∑ i, ∑ j ≥ i, f i j) =
      (∑ j, f 0 j) + ∑ i : Fin n, ∑ j ≥ i, f i.succ j.succ := by
  rw [Fin.sum_univ_succ]
  congr 1
  · have h : Finset.Ici (0 : Fin (n+1)) = Finset.univ := by ext; simp
    rw [h]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← Fin.map_succEmb_Ici, Finset.sum_map] <;> rfl

/-- The coefficient of a bracket moved to the first wedge slot exactly restores
the sign of insertion at its original slot. -/
theorem lie_wedge_signed_head (n : ℕ) (x : L) (v : Fin (n+1) → L) :
    ⁅x, exteriorPower.ιMulti K (n+1) v⁆ =
      ∑ i : Fin (n+1), (-1 : ℤ) ^ (i : ℕ) • exteriorPower.ιMulti K (n+1)
        (Matrix.vecCons ⁅x,v i⁆ (i.removeNth v)) := by
  rw [BGG.ExteriorPowerAction.lie_wedge]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Fin.insertNth_removeNth] using
    (exteriorPower.ιMulti K (n+1)).map_insertNth i ⁅x,v i⁆ (i.removeNth v)

end BGG.CEAugmentation
