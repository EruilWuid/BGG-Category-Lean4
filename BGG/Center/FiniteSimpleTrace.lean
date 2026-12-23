import BGG.Verma.IntegrableWeights
import BGG.Weight.RepresentationMatrix
import BGG.Center.DominantOrbit

/-! Actual finite-dimensional highest-weight representations for trace generation. -/
noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular LieModule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Every dominant integral weight supplies an actual finite matrix representation,
with an occurring highest weight and integral Weyl-bounded remaining weights. -/
theorem exists_finite_simple_weight_representation (μ : H →ₗ[K] K)
    (hμ : DominantIntegral H Δ μ) :
    ∃ (n : ℕ) (ρ : L →ₗ⁅K⁆ Matrix (Fin n) (Fin n) K) (χ : Fin n → H →ₗ[K] K),
      (∀ h : H, ρ (h:L) = Matrix.diagonal (fun i => χ i h)) ∧
      (∃ i, χ i = μ) ∧
      (∀ i, IntegralWeight H Δ (χ i)) ∧
      (∀ i, WeylBounded H Δ μ (χ i)) := by
  classical
  let M := Verma.SimpleQuotient H Δ μ
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  let : Module.Finite K M := Verma.simpleQuotient_finite_of_dominantIntegral H Δ μ hμ
  have hO := Verma.simpleQuotient_isInCategoryO H Δ μ
  obtain ⟨b,χ,hb⟩ := hO.2.1.exists_fin_weightBasis
  have hbound : ∀ i, WeylBounded H Δ μ (χ i) := by
    intro i g
    have hv : b i ∈ weightSpace M (χ i) := (mem_weightSpace _ _).mpr (hb i)
    obtain ⟨w,hw0,hw⟩ :=
      (Verma.simpleQuotient_weyl_weight H Δ μ hμ g (χ i)).mpr ⟨b i,b.ne_zero i,hv⟩
    exact Verma.weight_le_highest_of_surjective H Δ μ (Verma.maximalSubmodule H Δ μ).mkQ
      (Verma.maximalSubmodule H Δ μ).mkQ_surjective ((mem_weightSpace _ _).mp hw) hw0
  refine ⟨finrank K M, representationMatrix b, χ, ?_, ?_, ?_, hbound⟩
  · intro h
    exact representationMatrix_diagonal H b χ hb h
  · apply exists_index_of_weight_vector b χ hb (v := Verma.simpleGenerator H Δ μ)
    · exact (mem_weightSpace _ _).mpr (Verma.simpleGenerator_weight H Δ μ)
    · exact Verma.simpleGenerator_ne_zero H Δ μ
  · intro i
    exact integralWeight_of_weightLE H Δ (integralWeight_of_dominantIntegral H Δ hμ)
      (weylBounded_le H Δ (hbound i))

/-- The highest weight itself lies in its finite Weyl-bounded lower set. -/
theorem dominantIntegral_weylBounded (μ : H →ₗ[K] K) (hμ : DominantIntegral H Δ μ) :
    WeylBounded H Δ μ μ := by
  obtain ⟨n,ρ,χ,hdiag,⟨i,hi⟩,hint,hbound⟩ := exists_finite_simple_weight_representation H Δ μ hμ
  simpa only [hi] using hbound i

end BGG.Center
