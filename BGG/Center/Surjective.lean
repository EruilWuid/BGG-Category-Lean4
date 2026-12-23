import BGG.Center.DotTop
import BGG.Center.TraceGeneration
import BGG.Center.TraceHarishChandra
import BGG.Center.FiniteSimpleTrace
import BGG.Center.GradedSurjectivity
import BGG.Center.Injective

noncomputable section
namespace BGG.Center
open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Every homogeneous ordinary Weyl invariant has a central HC lift of bounded degree. -/
theorem homogeneous_invariant_mem_harishChandraTopImage (d : ℕ)
    {p : MvPolynomial Δ.support K} (hp : p.IsHomogeneous d)
    (hfix : ∀ g, ordinaryPolynomialAction H Δ g p = p) :
    p ∈ harishChandraTopImage H Δ d := by
  classical
  letI := Fintype.ofFinite (simpleReflectionGroup H Δ)
  apply invariant_homogeneous_mem_of_traceFamilies H Δ
    (ordinaryPolynomialAction H Δ) (cartanEquivDual H).symm d
    (harishChandraTopImage H Δ d) ?_ ?_ hp hfix
  · intro g μ
    exact ordinaryPolynomialAction_weightPolynomial_pow H Δ g μ d
  · intro μ hμ
    obtain ⟨n,ρ,χ,hdiag,htop,hint,hbound⟩ :=
      exists_finite_simple_weight_representation H Δ μ hμ
    refine ⟨n,χ,htop,hbound,?_⟩
    obtain ⟨z,hz,hztop⟩ := exists_central_harishChandra_top_trace H Δ ρ χ hdiag d
    have hs : (∑ j, weightPolynomial H (cartanBasis H Δ) (χ j)^d) ∈
        harishChandraTopImage H Δ d :=
      (mem_harishChandraTopImage H Δ d _).mpr ⟨z,hz,hztop⟩
    have ha := finiteGroupAverage_fixed (ordinaryPolynomialAction H Δ) _
      (harishChandraTopImage_invariant H Δ d hs)
    change (∑ j, finiteGroupAverage (ordinaryPolynomialAction H Δ)
      (weightPolynomial H (cartanBasis H Δ) (χ j)^d)) ∈ _
    rw [← map_sum, ha]
    exact hs

/-- Harish--Chandra surjectivity, proved via finite highest-weight representations and traces. -/
theorem harishChandraInvariantHom_surjective :
    Function.Surjective (harishChandraInvariantHom H Δ) := by
  apply algHom_surjective_of_top_lifts
  intro p
  exact (mem_harishChandraTopImage H Δ _ _).mp
    (homogeneous_invariant_mem_harishChandraTopImage H Δ _
      (homogeneousComponent_isHomogeneous _ _)
      (dotInvariant_homogeneousComponent H Δ p _ le_rfl))

/-- The full Harish--Chandra isomorphism with dot-invariant Cartan polynomials. -/
def harishChandraEquiv : Subalgebra.center K (UniversalEnvelopingAlgebra K L) ≃ₐ[K]
    dotInvariantPolynomials H Δ :=
  AlgEquiv.ofBijective (harishChandraInvariantHom H Δ)
    ⟨harishChandraInvariantHom_injective H Δ, harishChandraInvariantHom_surjective H Δ⟩

end BGG.Center

