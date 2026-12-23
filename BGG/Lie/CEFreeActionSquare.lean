import BGG.Lie.CEFreeAction

noncomputable section
namespace BGG.CEAugmentation
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
local notation "U" => UniversalEnvelopingAlgebra R L
local notation "ι" => (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ U)

/-- The two removed slots multiply into the free coefficient in removal order. -/
def freeDoubleActionSlot (n : ℕ) :
    L →ₗ[R] L →ₗ[R] AlternatingMap R L (U ⊗[R] (⋀[R]^n L)) (Fin n) where
  toFun x :=
    { toFun := fun y => (TensorProduct.mk R U _ (ι x * ι y)).compAlternatingMap
        (exteriorPower.ιMulti R n)
      map_add' := by intro y z; ext v; simp [mul_add, TensorProduct.add_tmul]
      map_smul' := by intro c y; ext v; simp [mul_smul_comm, TensorProduct.smul_tmul'] }
  map_add' := by intro x y; ext z v; simp [add_mul, TensorProduct.add_tmul]
  map_smul' := by intro c x; ext z v; simp [smul_mul_assoc, TensorProduct.smul_tmul']

private theorem freeActionBoundary_tmul_wedge (n : ℕ) (u : U) (v : Fin (n+1) → L) :
    freeActionBoundary n (u ⊗ₜ[R] exteriorPower.ιMulti R (n+1) v) =
      ∑ i : Fin (n+1), (-1 : ℤ) ^ (i : ℕ) •
        ((u * ι (v i)) ⊗ₜ[R] exteriorPower.ιMulti R n (i.removeNth v)) := by
  change u • freeActionWedge n (exteriorPower.ιMulti R (n+1) v) = _
  rw [freeActionWedge_ιMulti, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm u, TensorProduct.smul_tmul', smul_eq_mul]

/-- Two action boundaries yield one coefficient bracket for each pair of deleted slots. -/
theorem freeActionBoundary_square_wedge (n : ℕ) (v : Fin (n+2) → L) :
    freeActionBoundary n (freeActionBoundary (n+1)
      ((1 : U) ⊗ₜ[R] exteriorPower.ιMulti R (n+2) v)) =
    ∑ i : Fin (n+1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j : ℕ) •
      (ι ⁅v i.castSucc, v j.succ⁆ ⊗ₜ[R]
        exteriorPower.ιMulti R n (j.removeNth (i.castSucc.removeNth v))) := by
  let f := freeDoubleActionSlot (R := R) (L := L) n
  calc
    _ = AlternatingMap.alternatizeUncurryFin
        (AlternatingMap.alternatizeUncurryFinLM ∘ₗ f) v := by
      simp [freeActionBoundary_tmul_wedge, AlternatingMap.alternatizeUncurryFin_apply,
        f, freeDoubleActionSlot]
    _ = _ := by
      rw [AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [f, freeDoubleActionSlot, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.compAlternatingMap_apply, TensorProduct.mk_apply]
      have h := (UniversalEnvelopingAlgebra.ι R).map_lie (v i.castSucc) (v j.succ)
      change ι ⁅v i.castSucc, v j.succ⁆ =
        ι (v i.castSucc) * ι (v j.succ) - ι (v j.succ) * ι (v i.castSucc) at h
      rw [← TensorProduct.sub_tmul, h]

/-- The same expansion on a free generator with arbitrary left coefficient. -/
theorem freeActionBoundary_square_tmul_wedge (n : ℕ) (u : U) (v : Fin (n+2) → L) :
    freeActionBoundary n (freeActionBoundary (n+1)
      (u ⊗ₜ[R] exteriorPower.ιMulti R (n+2) v)) =
    u • (∑ i : Fin (n+1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j : ℕ) •
      (ι ⁅v i.castSucc, v j.succ⁆ ⊗ₜ[R]
        exteriorPower.ιMulti R n (j.removeNth (i.castSucc.removeNth v)))) := by
  rw [← freeActionBoundary_square_wedge, ← map_smul, ← map_smul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end BGG.CEAugmentation
