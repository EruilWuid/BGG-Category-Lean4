import BGG.Lie.ExteriorPowerAction
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! Weight addition for the natural exterior-power Lie action. -/
noncomputable section
namespace BGG.ExteriorPowerAction
open scoped BigOperators
variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Wedges of eigenvectors have the sum of the given eigenvalues. -/
theorem lie_wedge_of_eigenvectors (n : ℕ) (x : L) (v : Fin n → M) (c : Fin n → R)
    (hv : ∀ i, ⁅x, v i⁆ = c i • v i) :
    ⁅x, exteriorPower.ιMulti R n v⁆ = (∑ i, c i) • exteriorPower.ιMulti R n v := by
  classical
  rw [lie_wedge]
  calc
    (∑ i, exteriorPower.ιMulti R n (Function.update v i ⁅x, v i⁆)) =
        ∑ i, c i • exteriorPower.ιMulti R n v := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hv i, AlternatingMap.map_update_smul]
      have he : Function.update v i (v i) = v := by
        funext j
        by_cases h : j = i <;> simp [h]
      rw [he]
    _ = (∑ i, c i) • exteriorPower.ιMulti R n v := by rw [Finset.sum_smul]

/-- Actual weight vectors wedge to an actual vector of the summed weight. -/
theorem wedge_mem_weightSpace (n : ℕ) (v : Fin n → M) (χ : Fin n → L →ₗ[R] R)
    (hv : ∀ i, v i ∈ LieModule.weightSpace M (χ i)) :
    exteriorPower.ιMulti R n v ∈ LieModule.weightSpace (⋀[R]^n M) (∑ i, χ i) := by
  rw [LieModule.mem_weightSpace]
  intro x
  have h := lie_wedge_of_eigenvectors n x v (fun i => χ i x)
    (fun i => (LieModule.mem_weightSpace (χ i) (v i)).mp (hv i) x)
  simpa only [Finset.sum_apply] using h

/-- The ordered exterior basis consists of genuine eigenvectors.
The sum is over the ordered enumeration of the actual fixed-cardinality subset. -/
theorem lie_exteriorBasis {I : Type*} [LinearOrder I] (b : Module.Basis I R M)
    (n : ℕ) (x : L) (c : I → R) (hb : ∀ i, ⁅x, b i⁆ = c i • b i)
    (s : Set.powersetCard I n) :
    ⁅x, b.exteriorPower n s⁆ =
      (∑ i : Fin n, c (Set.powersetCard.ofFinEmbEquiv.symm s i)) • b.exteriorPower n s := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  apply lie_wedge_of_eigenvectors
  intro i
  exact hb _

end BGG.ExteriorPowerAction
