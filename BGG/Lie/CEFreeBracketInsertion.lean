import BGG.Lie.CEFreeBracketHead

noncomputable section
namespace BGG.CEAugmentation
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

theorem removeNth_succ_vecCons {n : ℕ} (i : Fin (n+1)) (x : L) (v : Fin (n+1) → L) :
    i.succ.removeNth (Matrix.vecCons x v) = Matrix.vecCons x (i.removeNth v) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [Fin.removeNth_apply, Fin.succ_succAbove_zero]
  · simp [Fin.removeNth_apply]

theorem wedge_swap_heads (n : ℕ) (x y : L) (w : Fin n → L) :
    exteriorPower.ιMulti K (n+2) (Matrix.vecCons y (Matrix.vecCons x w)) =
      -exteriorPower.ιMulti K (n+2) (Matrix.vecCons x (Matrix.vecCons y w)) := by
  have h := (exteriorPower.ιMulti K (n+2)).map_insertNth
    (0 : Fin (n+1)).succ x (Fin.cons y w)
  rw [Fin.insertNth_succ_cons, Fin.insertNth_zero'] at h
  simpa [Matrix.vecCons] using h

/-- Exterior multiplication on the left, viewed as a linear map on the tail. -/
def wedgePrepend (n : ℕ) (x : L) : (⋀[K]^n L) →ₗ[K] (⋀[K]^(n+1) L) :=
  exteriorPower.alternatingMapLinearEquiv ((exteriorPower.ιMulti K (n+1)).curryLeft x)

theorem freeAlternatizedBracket_vecCons [NeZero (2 : K)] (n : ℕ) (x : L)
    (v : Fin (n+2) → L) :
    freeAlternatizedBracket (n+1) (exteriorPower.ιMulti K (n+3) (Matrix.vecCons x v)) =
      -⁅x, exteriorPower.ιMulti K (n+2) v⁆ -
        wedgePrepend (n+1) x (freeAlternatizedBracket n (exteriorPower.ιMulti K (n+2) v)) := by
  rw [freeAlternatizedBracket_wedge, sum_triangle_head,
    lie_wedge_signed_head, freeAlternatizedBracket_wedge]
  have hs (i j : Fin (n+1)) :
      (-1 : ℤ)^((i.succ : ℕ) + (j.succ : ℕ)) = (-1 : ℤ)^((i : ℕ) + (j : ℕ)) := by
    rw [show (i.succ : ℕ) + (j.succ : ℕ) = ((i : ℕ) + (j : ℕ)) + 2 by simp only [Fin.val_succ]; omega, pow_add]
    ring
  have hc (i : Fin (n+1)) : i.succ.castSucc = i.castSucc.succ := rfl
  simp only [Fin.castSucc_zero, Fin.val_zero, zero_add, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.removeNth_zero, Fin.tail, hc, removeNth_succ_vecCons,
    hs, wedgePrepend, map_neg, map_sum, map_zsmul,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.curryLeft_apply_apply]
  simp_rw [wedge_swap_heads (K := K) n x, smul_neg, Finset.sum_neg_distrib]
  have ht : Fin.tail (Matrix.vecCons x v) = v := by funext k; rfl
  simp only [ht]
  abel

end BGG.CEAugmentation
