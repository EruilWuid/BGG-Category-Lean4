import BGG.Lie.CEFreeShuffleEvaluation
import BGG.Lie.CEFreeActionSquare

noncomputable section
namespace BGG.CEAugmentation
open scoped TensorProduct
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Insert the bracket of two distinguished slots ahead of the remaining exterior factors. -/
def freeBracketPairSlot (n : ℕ) :
    L →ₗ[K] L →ₗ[K] AlternatingMap K L (⋀[K]^(n+1) L) (Fin n) where
  toFun x :=
    { toFun := fun y => (exteriorPower.ιMulti K (n+1)).curryLeft ⁅x,y⁆
      map_add' := by intro y z; simp [lie_add]
      map_smul' := by intro c y; simp [lie_smul] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change (exteriorPower.ιMulti K (n+1)).curryLeft ⁅x+y,z⁆ = _
    rw [add_lie, map_add]
    rfl
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    change (exteriorPower.ιMulti K (n+1)).curryLeft ⁅c • x,z⁆ = _
    rw [smul_lie, map_smul]
    rfl

/-- The signed pair formula obtained by removing the two possible orders of every pair. -/
def freeAlternatizedBracket (n : ℕ) : (⋀[K]^(n+2) L) →ₗ[K] (⋀[K]^(n+1) L) :=
  -((2 : K)⁻¹ • exteriorPower.alternatingMapLinearEquiv
    (AlternatingMap.alternatizeUncurryFin (AlternatingMap.alternatizeUncurryFinLM ∘ₗ
      freeBracketPairSlot n)))

theorem freeAlternatizedBracket_wedge [NeZero (2 : K)] (n : ℕ) (v : Fin (n+2) → L) :
    freeAlternatizedBracket n (exteriorPower.ιMulti K (n+2) v) =
      -(∑ i : Fin (n+1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j : ℕ) •
        exteriorPower.ιMulti K (n+1) (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆
          (j.removeNth (i.castSucc.removeNth v)))) := by
  simp only [freeAlternatizedBracket, LinearMap.neg_apply, LinearMap.smul_apply,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_apply,
    Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let x := v i.castSucc
  let y := v j.succ
  let w := j.removeNth (i.castSucc.removeNth v)
  let g := (exteriorPower.ιMulti (M := L) K (n+1)).curryLeft
  change (2 : K)⁻¹ • ((-1 : ℤ) ^ (i + j : ℕ) • (g ⁅x,y⁆ w - g ⁅y,x⁆ w)) =
    (-1 : ℤ) ^ (i + j : ℕ) • g ⁅x,y⁆ w
  rw [← lie_skew y x, map_neg, AlternatingMap.neg_apply, sub_neg_eq_add,
    ← two_smul K, smul_comm (2 : K)⁻¹, smul_smul, inv_mul_cancel₀ (NeZero.ne _), one_smul]

/-- Isolate the coefficient contribution from a newly inserted bracket. The sum acts
on each of the surviving slots and keeps the inserted vector in the exterior factor. -/
theorem freeActionWedge_vecCons (n : ℕ) (z : L) (w : Fin n → L) :
    freeActionWedge n (exteriorPower.ιMulti K (n+1) (Matrix.vecCons z w)) =
      (UniversalEnvelopingAlgebra.ι K z) ⊗ₜ[K] exteriorPower.ιMulti K n w +
      ∑ k : Fin n, (-1 : ℤ) ^ (k.succ : ℕ) •
        ((UniversalEnvelopingAlgebra.ι K (w k)) ⊗ₜ[K]
          exteriorPower.ιMulti K n (k.succ.removeNth (Matrix.vecCons z w))) := by
  rw [freeActionWedge_ιMulti, Fin.sum_univ_succ]
  simp [Fin.removeNth_zero, Fin.tail, Function.comp_def]

/-- In the sum of the double action and the action after the bracket, the terms
acting on the freshly formed bracket cancel. -/
theorem freeAction_square_add_action_bracket [NeZero (2 : K)] (n : ℕ) (v : Fin (n+2) → L) :
    freeActionBoundary n (freeActionBoundary (n+1)
      ((1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K] exteriorPower.ιMulti K (n+2) v)) +
      freeActionWedge n (freeAlternatizedBracket n (exteriorPower.ιMulti K (n+2) v)) =
    -(∑ i : Fin (n+1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j : ℕ) •
      (∑ k : Fin n, (-1 : ℤ) ^ (k.succ : ℕ) •
        ((UniversalEnvelopingAlgebra.ι K ((j.removeNth (i.castSucc.removeNth v)) k)) ⊗ₜ[K]
          exteriorPower.ιMulti K n (k.succ.removeNth
            (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))))))) := by
  rw [freeActionBoundary_square_wedge, freeAlternatizedBracket_wedge]
  simp only [map_neg, map_sum, map_zsmul, freeActionWedge_vecCons, smul_add,
    Finset.sum_add_distrib]
  abel

end BGG.CEAugmentation
