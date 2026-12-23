import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Order.Preorder.Finite

/-! Linear independence of families with a unique leading coefficient. -/
namespace BGG
variable {R I : Type*} [Ring R] [PartialOrder I]

/-- A family supported below its index, with leading coefficient one, is independent.
Only finite linear combinations are involved; the functions may have infinite support. -/
theorem linearIndependent_of_unitriangular (f : I → I → R)
    (hdiag : ∀ i, f i i = 1) (hbelow : ∀ i j, ¬ j ≤ i → f i j = 0) :
    LinearIndependent R f := by
  classical
  apply linearIndependent_iff.mpr
  intro c hc
  by_contra hn
  obtain ⟨i, hi, hmax⟩ := c.support.exists_maximal (Finsupp.support_nonempty_iff.mpr hn)
  have hsum : (Finsupp.linearCombination R f c) i = c i := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [hdiag, mul_one]
    · intro j hj hji
      rw [hbelow j i (fun hle => hji (le_antisymm (hmax hj hle) hle)), mul_zero]
    · exact fun h => (h hi).elim
  have hz : c i = 0 := hsum.symm.trans (congrFun hc i)
  exact (Finsupp.mem_support_iff.mp hi) hz

end BGG
