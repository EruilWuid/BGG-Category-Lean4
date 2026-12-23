import BGG.Weight.WeylDiscriminant

/-! The first possible nonzero alternating moment in Weyl's dimension formula. -/
noncomputable section
namespace BGG.Center.WeylDimensionAlternant
open LieAlgebra.IsKilling BGG.Weight MvPolynomial WeylReflectionPolynomial
open scoped Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "P" => RootWords.positiveRoots (rootSystem H) Δ
local notation "D" => discriminant H Δ
local notation "A" => polynomial H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The product of the positive coroot forms has exactly one degree per root. -/
theorem discriminant_degree : (D).totalDegree = (P).card := by
  have hd : (D).IsHomogeneous (P).card := by
    have h := MvPolynomial.IsHomogeneous.prod (P) (rootLine H Δ) (fun _ => 1)
      (fun i _ => basisLinearPolynomial_homogeneous (cartanBasis H Δ) ((rootSystem H).coroot i))
    simpa [discriminant] using h
  exact hd.totalDegree (discriminant_ne_zero H Δ)

/-- Every alternating moment is divisible by the full coroot discriminant. -/
theorem discriminant_dvd_moment (h : H) (n : ℕ) : D ∣ A h n := by
  apply discriminant_dvd_of_anti
  intro i
  exact alternate_simple H Δ _ i

/-- All moments below the number of positive roots vanish identically. -/
theorem moment_eq_zero (h : H) {n : ℕ} (hn : n < (P).card) : A h n = 0 := by
  obtain ⟨q,hq⟩ := discriminant_dvd_moment H Δ h n
  by_contra hne
  have hq₀ : q ≠ 0 := fun he => hne (by rw [hq,he,mul_zero])
  have hd := degree_le H Δ h n
  rw [hq,totalDegree_mul_of_isDomain (discriminant_ne_zero H Δ) hq₀,
    discriminant_degree] at hd
  omega

/-- At the critical degree the quotient is a scalar independent of the weight. -/
theorem moment_eq_discriminant_mul_const (h : H) :
    ∃ c : K, A h (P).card = D * MvPolynomial.C c := by
  obtain ⟨q,hq⟩ := discriminant_dvd_moment H Δ h (P).card
  have hz : q.totalDegree = 0 := by
    by_cases he : q = 0
    · simp [he]
    have hd := degree_le H Δ h (P).card
    rw [hq,totalDegree_mul_of_isDomain (discriminant_ne_zero H Δ) he,
      discriminant_degree] at hd
    omega
  exact ⟨q.coeff 0,hq.trans (congrArg (fun z => D * z) (totalDegree_eq_zero_iff_eq_C.mp hz))⟩

/-- Evaluation gives the product of positive coroot pairings with a common scalar. -/
theorem critical_moment_evaluation (h : H) :
    ∃ c : K, ∀ μ : H →ₗ[K] K, aeval (weightCoordinates H Δ μ) (A h (P).card) =
      (∏ i ∈ P, μ ((rootSystem H).coroot i)) * c := by
  obtain ⟨c,hc⟩ := moment_eq_discriminant_mul_const H Δ h
  refine ⟨c,fun μ => ?_⟩
  rw [hc,map_mul,aeval_C,discriminant,map_prod]
  simp only [rootLine,eval_cartanPolynomialGenerator]
  rfl

/-- Comparing two weights eliminates the common coefficient without dividing by it. -/
theorem critical_moment_cross_mul (h : H) (μ ν : H →ₗ[K] K) :
    aeval (weightCoordinates H Δ μ) (A h (P).card) * (∏ i ∈ P, ν ((rootSystem H).coroot i)) =
      aeval (weightCoordinates H Δ ν) (A h (P).card) * (∏ i ∈ P, μ ((rootSystem H).coroot i)) := by
  obtain ⟨c,hc⟩ := critical_moment_evaluation H Δ h
  rw [hc,hc]
  ac_rfl

end BGG.Center.WeylDimensionAlternant