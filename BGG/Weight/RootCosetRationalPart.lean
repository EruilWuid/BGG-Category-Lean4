import BGG.Weight.RootCosetRhoShift
import BGG.Verma.FiniteSimpleRationalNorm
import BGG.Center.PowerSpan
import BGG.Center.DotOrbit

/-! Rational orbit displacements for the integral reflection subgroup at an arbitrary weight. -/

noncomputable section

namespace BGG.Weight.RootCosetRationalPart

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Verma.FiniteSimpleRationalNorm
open scoped Classical BigOperators
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat

section Average

variable {G M : Type*} [Group G] [Fintype G] [AddCommGroup M] [Module ℚ M]

/-- If all orbit displacements lie in a rational subspace, subtracting the invariant average
leaves a vector in that subspace. -/
theorem sub_average_mem (ρ : G →* Module.End ℚ M) (S : Submodule ℚ M) (x : M)
    (hx : ∀ g : G, ρ g x - x ∈ S) : x - Center.finiteGroupAverage ρ x ∈ S := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (Fintype.card G : ℚ)⁻¹ • (∑ g : G, (x - ρ g x)) = x - Center.finiteGroupAverage ρ x := by
    simp only [Center.finiteGroupAverage, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_sub_distrib,
      smul_sub, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ hn, one_smul]
  rw [← hsum]
  exact S.smul_mem _ (Submodule.sum_mem S (fun g _ => by simpa only [neg_sub] using S.neg_mem (hx g)))

end Average

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

/-- The integral root lattice is contained in the actual rational root span. -/
theorem rootLattice_le_rootSpan : rootLattice H ≤ ((rootSystem H).rootSpan ℚ).toAddSubgroup := by
  rw [rootLattice, AddSubgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  exact ((rootSystem H).rootSpanMem ℚ i).property

/-- The actual coset stabilizer acts linearly on the weights after restricting scalars. -/
def action (ξ : H →ₗ[K] K) : rootCosetStabilizer H ξ →* Module.End ℚ (H →ₗ[K] K) where
  toFun g := g.val.weightEquiv.toLinearMap.restrictScalars ℚ
  map_one' := by
    apply LinearMap.ext
    intro x
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change ((g.val * h.val).weightEquiv x) = g.val.weightEquiv (h.val.weightEquiv x)
    rw [RootPairing.Equiv.mul_eq_comp, RootPairing.Equiv.weightEquiv_comp_toLin, LinearEquiv.trans_apply]

/-- A rational weight has exactly the same displacements as the original weight along its
root-coset stabilizer. The difference is fixed by every element of that subgroup. -/
theorem exists_rationalPart (ξ : H →ₗ[K] K) :
    ∃ η : (rootSystem H).rootSpan ℚ, ∀ g : rootCosetStabilizer H ξ,
      g.val.weightEquiv ξ - ξ = g.val.weightEquiv (η : H →ₗ[K] K) - (η : H →ₗ[K] K) := by
  letI := Center.rootAutomorphism_finite (rootSystem H)
  letI := Fintype.ofFinite (rootCosetStabilizer H ξ)
  let ρ := action H ξ
  let a := Center.finiteGroupAverage ρ ξ
  have hm : ξ - a ∈ (rootSystem H).rootSpan ℚ :=
    sub_average_mem ρ _ ξ (fun g => rootLattice_le_rootSpan H g.property.2)
  refine ⟨⟨ξ-a,hm⟩, ?_⟩
  intro g
  change ρ g ξ - ξ = ρ g (ξ-a) - (ξ-a)
  rw [map_sub, show ρ g a = a from Center.finiteGroupAverage_invariant ρ ξ g]
  abel

/-- Equal stabilizer displacements imply equal evaluations at every integral coroot. -/
theorem coroot_eq_of_equal_displacements (ξ x y : H →ₗ[K] K)
    (he : ∀ g : rootCosetStabilizer H ξ, g.val.weightEquiv x - x = g.val.weightEquiv y - y)
    (α : H.root) (hα : IntegralRoot H ξ α) :
    x ((rootSystem H).coroot α) = y ((rootSystem H).coroot α) := by
  let g : rootCosetStabilizer H ξ := ⟨RootPairing.Equiv.reflection (rootSystem H) α,
    integralReflection_mem_rootCosetStabilizer H ξ α hα⟩
  have hs := he g
  change (rootSystem H).reflection α x - x = (rootSystem H).reflection α y - y at hs
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply] at hs
  have hn : -(x ((rootSystem H).coroot α) • (rootSystem H).root α) =
      -(y ((rootSystem H).coroot α) • (rootSystem H).root α) := by
    convert hs using 1 <;> abel
  exact (smul_left_injective K ((rootSystem H).ne_zero α)) (neg_injective hn)

/-- The rational representative of a weight agrees on every integral coroot. -/
theorem coroot_eq_of_displacements (ξ η : H →ₗ[K] K)
    (he : ∀ g : rootCosetStabilizer H ξ, g.val.weightEquiv ξ - ξ = g.val.weightEquiv η - η)
    (α : H.root) (hα : IntegralRoot H ξ α) :
    ξ ((rootSystem H).coroot α) = η ((rootSystem H).coroot α) :=
  coroot_eq_of_equal_displacements H ξ ξ η he α hα

/-- Compatible weights admit rational representatives for both shifted weights whose difference
is the original translation weight and whose orbit displacements are unchanged. -/
theorem exists_shifted_rationalParts (Δ : (rootSystem H).Base) (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) :
    ∃ η ζ : (rootSystem H).rootSpan ℚ,
      (ζ : H →ₗ[K] K) - (η : H →ₗ[K] K) = mu-lam ∧
        ∀ g : rootCosetStabilizer H (lam + Center.rho H Δ),
          (g.val.weightEquiv (lam + Center.rho H Δ) - (lam + Center.rho H Δ) =
            g.val.weightEquiv (η : H →ₗ[K] K) - (η : H →ₗ[K] K)) ∧
          (g.val.weightEquiv (mu + Center.rho H Δ) - (mu + Center.rho H Δ) =
            g.val.weightEquiv (ζ : H →ₗ[K] K) - (ζ : H →ₗ[K] K)) := by
  obtain ⟨η, hη⟩ := exists_rationalPart H (lam + Center.rho H Δ)
  let δ := rationalWeight H Δ (mu-lam) h
  refine ⟨η, η+δ, ?_, fun g => ⟨hη g, ?_⟩⟩
  · change ((η : H →ₗ[K] K) + (mu-lam)) - (η : H →ₗ[K] K) = mu-lam
    abel
  · have hm : mu + Center.rho H Δ = (lam + Center.rho H Δ) + (mu-lam) := by abel
    let f := g.val.weightEquiv
    change f (mu + Center.rho H Δ) - (mu + Center.rho H Δ) =
      f ((η : H →ₗ[K] K) + (mu-lam)) - ((η : H →ₗ[K] K) + (mu-lam))
    calc
      _ = (f (lam + Center.rho H Δ) - (lam + Center.rho H Δ)) + (f (mu-lam) - (mu-lam)) := by
        rw [hm, map_add]
        abel
      _ = (f (η : H →ₗ[K] K) - (η : H →ₗ[K] K)) + (f (mu-lam) - (mu-lam)) := by rw [hη g]
      _ = _ := by rw [map_add]; abel

end BGG.Weight.RootCosetRationalPart
