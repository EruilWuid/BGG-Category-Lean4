import BGG.Center.TraceLift
import BGG.Center.RootFilteredProjection

noncomputable section
namespace BGG.Center
open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L J : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [Fintype J] [DecidableEq J]

theorem centralTrace_harishChandra_top {n : ℕ} (e : Fin n ≃ (Δ.support ⊕ H.root))
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (μ : J → Module.Dual K H)
    (hρ : ∀ h : H, ρ h = Matrix.diagonal (fun j => μ j h)) (d : ℕ) :
    let b := (fullRootBasis H (cartanBasis H Δ)).reindex e.symm
    (centralPolynomial H Δ (centralTrace b ρ d)).totalDegree ≤ d ∧
      homogeneousComponent d (centralPolynomial H Δ (centralTrace b ρ d)) =
        ∑ j, weightPolynomial H (cartanBasis H Δ) (μ j) ^ d := by
  dsimp only
  let b := (fullRootBasis H (cartanBasis H Δ)).reindex e.symm
  have hf := centralTrace_mem_wordFiltration b ρ d
  constructor
  · exact cartanPolynomial_totalDegree_le H Δ (cartanBasis H Δ) d
      (harishChandraProjection_mem_wordFiltration H Δ b (cartanBasis H Δ) d hf)
  · cases d with
    | zero =>
      have hz : (centralTrace b ρ 0).val = ∑ _ : J, (1 : UniversalEnvelopingAlgebra K L) := by
        simp [centralTrace, quantumTrace, Matrix.trace, Matrix.diag_apply]
      change homogeneousComponent 0 (cartanPolynomial H Δ
        (harishChandraProjection H Δ (centralTrace b ρ 0).val)) = _
      rw [hz, map_sum]
      simp only [harishChandraProjection_one, map_sum, map_one, pow_zero]
      apply Finset.sum_congr rfl
      intro i hi
      exact homogeneousComponent_eq_self (isHomogeneous_one _ _)
    | succ d =>
      have ht := harishChandraProjection_root_polynomial_top H Δ e d hf
      have hh := homogeneousComponent_eq_zero (d+1) _ (Nat.lt_succ_of_le ht)
      rw [map_sub, sub_eq_zero] at hh
      change homogeneousComponent (d+1) (cartanPolynomial H Δ
        (harishChandraProjection H Δ (centralTrace b ρ (d+1)).val)) = _
      rw [hh, ← cartanRestriction_homogeneousComponent,
        renameEquiv_apply, ← rename_homogeneousComponent]
      change cartanRestriction (renameEquiv K e
        (polynomialSymbol b (d+1) (centralTrace b ρ (d+1)).val)) = _
      rw [centralTrace_polynomialSymbol]
      change cartanRestriction (renameEquiv K e (tracePolynomial b killingDual ρ (d+1))) = _
      rw [tracePolynomial_rename]
      have hb : b.reindex e = fullRootBasis H (cartanBasis H Δ) := by ext i; simp [b]
      rw [hb]
      exact killingTracePolynomial_restriction H (cartanBasis H Δ) ρ μ hρ (d+1)

/-- Every trace power sum of the weights is the highest HC term of an actual central element. -/
theorem exists_central_harishChandra_top_trace
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (μ : J → Module.Dual K H)
    (hρ : ∀ h : H, ρ h = Matrix.diagonal (fun j => μ j h)) (d : ℕ) :
    ∃ z : Subalgebra.center K (UniversalEnvelopingAlgebra K L),
      (centralPolynomial H Δ z).totalDegree ≤ d ∧
      homogeneousComponent d (centralPolynomial H Δ z) =
        ∑ j, weightPolynomial H (cartanBasis H Δ) (μ j) ^ d := by
  classical
  letI := Fintype.ofFinite (Δ.support ⊕ H.root)
  let e := (Fintype.equivFin (Δ.support ⊕ H.root)).symm
  exact ⟨centralTrace ((fullRootBasis H (cartanBasis H Δ)).reindex e.symm) ρ d,
    centralTrace_harishChandra_top H Δ e ρ μ hρ d⟩

end BGG.Center

