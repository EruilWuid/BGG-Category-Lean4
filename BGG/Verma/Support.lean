import BGG.Verma.Weights
import BGG.Weight.Order

/-! Every weight of a Verma module is below its highest weight in the root order. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
attribute [local instance] lieRingModule lieModule

theorem monomialWeight_le_highest (w : PBW.OrderedWord (finrank K (nNeg H Δ))) :
    WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i)
      (monomialWeight H Δ μ w) μ := by
  classical
  let c : Δ.support →₀ ℕ := Finsupp.equivFunOnFinite.symm (negativeWordCoefficients H Δ w.val)
  refine ⟨c, ?_⟩
  have hp : positiveCombination (k := K) (fun i : Δ.support => (rootSystem H).root i) c =
      ∑ i, negativeWordCoefficients H Δ w.val i • (rootSystem H).root i := by
    simp only [positiveCombination, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      Finsupp.linearCombination_apply]
    rw [Finsupp.sum_fintype _ _ (by intro i; simp)]
    simp [c, Nat.cast_smul_eq_nsmul]
  rw [hp]
  simp only [monomialWeight, negativeWordWeight, negativeWordWeight_eq, negativeCombination]
  abel

/-- A nonzero vector in a Verma weight space has weight at most the highest weight. -/
theorem weight_le_highest {χ : H →ₗ[K] K} {v : Space H Δ μ}
    (hv : v ∈ LieModule.weightSpace (Space H Δ μ) χ) (hn : v ≠ 0) :
    WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) χ μ := by
  classical
  let b := monomialBasis H Δ μ
  have hr : b.repr v ≠ 0 := by
    intro he
    exact hn (b.repr.injective (he.trans (map_zero b.repr).symm))
  obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hr
  have hs : v ∈ Submodule.span K (b '' {w | monomialWeight H Δ μ w = χ}) := by
    rw [← BGG.weightSpace_eq_span_basis b (monomialWeight H Δ μ) (monomialBasis_weight H Δ μ)]
    exact hv
  have he : monomialWeight H Δ μ w = χ := (b.mem_span_image.mp hs) hw
  rw [← he]
  exact monomialWeight_le_highest H Δ μ w

/-- Every U(g)-endomorphism of a Verma module is a unique scalar. -/
theorem endomorphism_eq_scalar
    (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Space H Δ μ) :
    ∃! c : K, f = c • LinearMap.id := by
  have hm : f (generator H Δ μ) ∈ LieModule.weightSpace (Space H Δ μ) μ := by
    rw [LieModule.mem_weightSpace]
    intro h
    change UniversalEnvelopingAlgebra.ι K (h : L) • f (generator H Δ μ) = _
    rw [← map_smul, HighestWeightQuotient.cartan_generator]
    exact (f.restrictScalars K).map_smul (μ h) (generator H Δ μ)
  change f (generator H Δ μ) ∈ (LieModule.weightSpace (Space H Δ μ) μ).toSubmodule at hm
  rw [highestWeightSpace_eq_span] at hm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨c, ?_, ?_⟩
  · apply HighestWeightQuotient.hom_ext H (nPos H Δ) μ
    exact hc.symm
  · intro d hd
    apply smul_left_injective K (generator_ne_zero H Δ μ)
    have he := LinearMap.congr_fun hd (generator H Δ μ)
    exact he.symm.trans hc.symm

end BGG.Verma

