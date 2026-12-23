import BGG.Center.SimpleReflection
import BGG.CategoryO.Simple

/-! Necessary dominant-integral conditions for finite-dimensional highest-weight modules. -/
noncomputable section
namespace BGG
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Dominant integrality expressed by values on the actual simple coroots. -/
def DominantIntegral (μ : H →ₗ[K] K) : Prop :=
  ∀ i : Δ.support, ∃ n : ℕ, μ ((generatorBasis H Δ).h' i) = (n : K)

/-- A nonzero highest-weight vector in a finite-dimensional representation has
nonnegative integral simple-coroot eigenvalues. -/
theorem dominantIntegral_of_finite_highestWeight
    {M : Type*} [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
    [Module.Finite K M] (μ : H →ₗ[K] K) {v : M} (hv0 : v ≠ 0)
    (hv : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) μ v) :
    DominantIntegral H Δ μ := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  intro i
  have hp : ((generatorBasis H Δ).sl2 i).HasPrimitiveVectorWith v
      (μ ((generatorBasis H Δ).h' i)) :=
    { ne_zero := hv0
      lie_h := hv.2 ((generatorBasis H Δ).h' i)
      lie_e := hv.1 ⟨(generatorBasis H Δ).e i,
        LieSubalgebra.subset_lieSpan (Set.mem_range_self i)⟩ }
  exact hp.exists_nat

/-- Finite-dimensional irreducible highest-weight quotients have dominant integral weight. -/
theorem Verma.dominantIntegral_of_simpleQuotient_finite (μ : H →ₗ[K] K)
    [Module.Finite K (Verma.SimpleQuotient H Δ μ)] : DominantIntegral H Δ μ := by
  apply dominantIntegral_of_finite_highestWeight H Δ μ (Verma.simpleGenerator_ne_zero H Δ μ)
  refine ⟨?_, Verma.simpleGenerator_weight H Δ μ⟩
  intro x
  change UniversalEnvelopingAlgebra.ι K (x : L) •
    (Verma.maximalSubmodule H Δ μ).mkQ (Verma.generator H Δ μ) = 0
  rw [← map_smul, HighestWeightQuotient.positive_generator, map_zero]

/-- In every nontrivial root direction, a Verma module is infinite-dimensional. -/
theorem Verma.not_finite_of_simpleRoot (μ : H →ₗ[K] K) (i : Δ.support) :
    ¬ Module.Finite K (Verma.Space H Δ μ) := by
  intro hfin
  let := hfin
  let := Verma.lieRingModule H Δ μ
  let := Verma.lieModule H Δ μ
  obtain ⟨n, hn⟩ := (Center.generator_primitive H Δ μ i).exists_nat
  exact Center.lowerVector_ne_zero H Δ μ i (n+1)
    ((Center.generator_primitive H Δ μ i).pow_toEnd_f_eq_zero_of_eq_nat hn)

end BGG
