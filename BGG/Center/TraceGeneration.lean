import BGG.Center.DominantOrbit
import BGG.Center.PowerSpanCoordinates

noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup V] [Module K V]

/-- Triangular elimination of orbit sums from finite highest-weight families.
Only the occurrence of the highest weight is needed; its multiplicity may be arbitrary. -/
theorem orbitValues_mem_of_traceFamilies
    (S : Submodule K V) (F : (H →ₗ[K] K) → V)
    (hF : ∀ (g : simpleReflectionGroup H Δ) μ, F (g • μ) = F μ)
    (hfamily : ∀ μ, DominantIntegral H Δ μ →
      ∃ n, ∃ χ : Fin n → (H →ₗ[K] K),
        (∃ j, χ j = μ) ∧ (∀ j, WeylBounded H Δ μ (χ j)) ∧
        (∑ j, F (χ j)) ∈ S)
    {μ : H →ₗ[K] K} (hμ : DominantIntegral H Δ μ) : F μ ∈ S := by
  classical
  obtain ⟨n₀, χ₀, ⟨j₀, hj₀⟩, hb₀, ht₀⟩ := hfamily μ hμ
  have hbμ : WeylBounded H Δ μ μ := hj₀ ▸ hb₀ j₀
  apply dominant_weylBounded_induction H Δ μ (fun ν => F ν ∈ S) _ hbμ hμ
  intro ν hdν hbν ih
  obtain ⟨n, χ, ⟨jtop, hjtop⟩, hb, ht⟩ := hfamily ν hdν
  let T : Finset (Fin n) := Finset.univ.filter
    (fun j => ∃ g : simpleReflectionGroup H Δ, g • χ j = ν)
  have hT : T.Nonempty := by
    refine ⟨jtop, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨1, by simpa only [one_smul] using hjtop⟩
  have htop : ∑ j ∈ T, F (χ j) = (T.card : K) • F ν := by
    calc
      ∑ j ∈ T, F (χ j) = ∑ _j ∈ T, F ν := by
        apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨g, hg⟩ := (Finset.mem_filter.mp hj).2
        rw [← hF g (χ j), hg]
      _ = (T.card : K) • F ν := by simp [Nat.cast_smul_eq_nsmul]
  have hrest : (∑ j ∈ Finset.univ \ T, F (χ j)) ∈ S := by
    apply Submodule.sum_mem
    intro j hj
    have hjnot : j ∉ T := (Finset.mem_sdiff.mp hj).2
    have hint := integralWeight_of_weightLE H Δ
      (integralWeight_of_dominantIntegral H Δ hdν) (weylBounded_le H Δ (hb j))
    obtain ⟨g, hdg⟩ := exists_dominantIntegral_in_weyl_orbit H Δ hint
    have hbg : WeylBounded H Δ ν (g • χ j) := weylBounded_smul H Δ (hb j) g
    have hle := weylBounded_le H Δ hbg
    have hne : g • χ j ≠ ν := by
      intro he
      exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, he⟩)
    have hbound : WeylBounded H Δ μ (g • χ j) := by
      intro w
      exact weightLE_trans (hbg w) (weylBounded_le H Δ hbν)
    rw [← hF g (χ j)]
    exact ih _ hdg hbound hle hne
  have hsum : (T.card : K) • F ν ∈ S := by
    have he := Finset.sum_sdiff (Finset.subset_univ T) (f := fun j => F (χ j))
    rw [htop] at he
    exact (S.add_mem_iff_right hrest).mp (he ▸ ht)
  have hc : (T.card : K) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hT)
  exact (S.smul_mem_iff hc).mp hsum

section PolynomialGeneration
variable [Fintype (simpleReflectionGroup H Δ)]

/-- Averaging is unchanged by applying a group element to its argument. -/
theorem finiteGroupAverage_action {G W : Type*} [Group G] [Fintype G]
    [AddCommGroup W] [Module K W] (ρ : G →* Module.End K W) (v : W) (h : G) :
    finiteGroupAverage ρ (ρ h v) = finiteGroupAverage ρ v := by
  simp only [finiteGroupAverage, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  have he (g : G) : ρ g (ρ h v) = ρ (g*h) v := by rw [map_mul]; rfl
  simp only [he]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => rfl)

/-- Averaged powers of a weight under any Cartan duality. -/
def averagedWeightPower
    (ρ : simpleReflectionGroup H Δ →* Module.End K (MvPolynomial Δ.support K))
    (sharp : (H →ₗ[K] K) ≃ₗ[K] H) (d : ℕ) (μ : H →ₗ[K] K) :
    MvPolynomial Δ.support K :=
  finiteGroupAverage ρ (((cartanBasis H Δ).constr K MvPolynomial.X (sharp μ)) ^ d)

theorem averagedWeightPower_invariant
    (ρ : simpleReflectionGroup H Δ →* Module.End K (MvPolynomial Δ.support K))
    (sharp : (H →ₗ[K] K) ≃ₗ[K] H) (d : ℕ)
    (heq : ∀ (g : simpleReflectionGroup H Δ) μ,
      ρ g (((cartanBasis H Δ).constr K MvPolynomial.X (sharp μ)) ^ d) =
        ((cartanBasis H Δ).constr K MvPolynomial.X (sharp (g • μ))) ^ d)
    (g : simpleReflectionGroup H Δ) (μ : H →ₗ[K] K) :
    averagedWeightPower H Δ ρ sharp d (g • μ) = averagedWeightPower H Δ ρ sharp d μ := by
  unfold averagedWeightPower
  rw [← heq, finiteGroupAverage_action]

/-- Finite highest-weight trace families generate every homogeneous invariant.
The span assertion is proved from the natural-number grid, not assumed. -/
theorem invariant_homogeneous_mem_of_traceFamilies
    (ρ : simpleReflectionGroup H Δ →* Module.End K (MvPolynomial Δ.support K))
    (sharp : (H →ₗ[K] K) ≃ₗ[K] H) (d : ℕ)
    (S : Submodule K (MvPolynomial Δ.support K))
    (heq : ∀ (g : simpleReflectionGroup H Δ) μ,
      ρ g (((cartanBasis H Δ).constr K MvPolynomial.X (sharp μ)) ^ d) =
        ((cartanBasis H Δ).constr K MvPolynomial.X (sharp (g • μ))) ^ d)
    (hfamily : ∀ μ, DominantIntegral H Δ μ →
      ∃ n, ∃ χ : Fin n → (H →ₗ[K] K),
        (∃ j, χ j = μ) ∧ (∀ j, WeylBounded H Δ μ (χ j)) ∧
        (∑ j, averagedWeightPower H Δ ρ sharp d (χ j)) ∈ S)
    {p : MvPolynomial Δ.support K} (hp : p.IsHomogeneous d)
    (hfix : ∀ g, ρ g p = p) : p ∈ S := by
  classical
  have hspan := invariant_homogeneous_mem_span_average_dual_nat_powers
    ρ (cartanBasis H Δ) sharp d hp hfix
  apply (Submodule.span_le.mpr ?_) hspan
  rintro _ ⟨a, rfl⟩
  change averagedWeightPower H Δ ρ sharp d
    ((cartanBasis H Δ).constr K (fun i => (a i : K))) ∈ S
  apply orbitValues_mem_of_traceFamilies H Δ S
    (averagedWeightPower H Δ ρ sharp d)
    (averagedWeightPower_invariant H Δ ρ sharp d heq) hfamily
  intro i
  refine ⟨a i, ?_⟩
  rw [← cartanBasis_apply, Basis.constr_basis]

end PolynomialGeneration
end BGG.Center


