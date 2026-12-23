import BGG.Verma.Dominant
import BGG.Verma.LocallyNilpotent

/-! The integrability steps for dominant-integral irreducible highest-weight modules. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

/-- The simple lowering relation holds in the irreducible quotient, without any
finite-dimensionality assumption. -/
theorem simpleGenerator_lowering_relation (i : Δ.support) (n : ℕ)
    (hμ : μ ((generatorBasis H Δ).h' i) = (n : K)) :
    UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i) ^ (n+1) •
      simpleGenerator H Δ μ = 0 := by
  let : IsSimpleModule (UniversalEnvelopingAlgebra K L) (SimpleQuotient H Δ μ) :=
    simpleQuotient_isSimple H Δ μ
  let ν := μ - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i
  let f : Space H Δ ν →ₗ[UniversalEnvelopingAlgebra K L] SimpleQuotient H Δ μ :=
    (maximalSubmodule H Δ μ).mkQ.comp (Center.reflectionVermaHom H Δ μ i n hμ)
  have hfgen : f (generator H Δ ν) =
      UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i) ^ (n+1) •
        simpleGenerator H Δ μ := by
    simp only [f, ν, LinearMap.comp_apply, Center.reflectionVermaHom_generator,
      Center.lowerVector_eq_pow_smul, map_smul]
    rfl
  by_contra hn
  have hf0 : f ≠ 0 := by
    intro hz
    apply hn
    rw [← hfgen, hz]
    rfl
  have hsurj := LinearMap.surjective_of_ne_zero hf0
  have hμν := weight_le_highest_of_surjective H Δ ν f hsurj
    (simpleGenerator_weight H Δ μ) (simpleGenerator_ne_zero H Δ μ)
  have hνμ : WeightLE (k := K) (fun j : Δ.support => (rootSystem H).root j) ν μ := by
    refine ⟨Finsupp.single i (n+1), ?_⟩
    rw [positiveCombination_single, ← generatorBasis_baseSupp H Δ i]
    dsimp [ν]
    abel
  have he : μ = ν := weightLE_antisymm Δ.linearIndepOn_root hμν hνμ
  have hzero : ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i = 0 := by
    change μ = μ - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i at he
    exact sub_eq_self.mp he.symm
  rcases smul_eq_zero.mp hzero with hscalar | hroot
  · exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hscalar
  · exact (generatorBasis H Δ).linearIndependent_baseSupp.ne_zero i hroot

/-- Dominant integrality gives local nilpotence of every simple lowering operator
on the highest-weight generator. -/
theorem simpleGenerator_lowering_nilpotent (hμ : DominantIntegral H Δ μ) (i : Δ.support) :
    ∃ n : ℕ, UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i) ^ n •
      simpleGenerator H Δ μ = 0 := by
  obtain ⟨n, hn⟩ := hμ i
  exact ⟨n+1, simpleGenerator_lowering_relation H Δ μ i n hn⟩

/-- Simple positive root vectors have nilpotent adjoint action. -/
theorem simple_raising_ad_nilpotent (i : Δ.support) :
    IsNilpotent (LieAlgebra.ad K L ((generatorBasis H Δ).e i)) := by
  apply LieAlgebra.isNilpotent_ad_of_mem_rootSpace H
    (χ := (generatorBasis H Δ).baseSupp i)
  · intro he
    apply (generatorBasis H Δ).linearIndependent_baseSupp.ne_zero i
    exact DFunLike.coe_injective he
  · apply LieModule.weightSpace_le_genWeightSpace
    apply (LieModule.mem_weightSpace _ _).mpr
    intro h
    exact ((generatorBasis H Δ).baseSupp_apply_smul_e i h).symm

/-- Simple negative root vectors have nilpotent adjoint action. -/
theorem simple_lowering_ad_nilpotent (i : Δ.support) :
    IsNilpotent (LieAlgebra.ad K L ((generatorBasis H Δ).f i)) := by
  apply LieAlgebra.isNilpotent_ad_of_mem_rootSpace H
    (χ := (-(generatorBasis H Δ).baseSupp i : H →ₗ[K] K))
  · intro he
    apply (generatorBasis H Δ).linearIndependent_baseSupp.ne_zero i
    exact neg_eq_zero.mp (DFunLike.coe_injective he)
  · apply LieModule.weightSpace_le_genWeightSpace
    apply (LieModule.mem_weightSpace _ _).mpr
    intro h
    simpa only [LinearMap.neg_apply, neg_smul, neg_neg] using
      congrArg Neg.neg ((generatorBasis H Δ).baseSupp_apply_smul_f i h).symm

/-- Each lowering operator is locally nilpotent on the whole dominant-integral
simple quotient. -/
theorem simpleQuotient_lowering_locallyNilpotent
    (hμ : DominantIntegral H Δ μ) (i : Δ.support) (m : SimpleQuotient H Δ μ) :
    ∃ n : ℕ, UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i) ^ n • m = 0 := by
  let : IsSimpleModule (UniversalEnvelopingAlgebra K L) (SimpleQuotient H Δ μ) :=
    simpleQuotient_isSimple H Δ μ
  apply locallyNilpotent_of_mem_envelopingSpan _ (simple_lowering_ad_nilpotent H Δ i)
    {simpleGenerator H Δ μ}
  · intro v hv
    obtain rfl := Set.mem_singleton_iff.mp hv
    exact simpleGenerator_lowering_nilpotent H Δ μ hμ i
  · rw [IsSimpleModule.span_singleton_eq_top _ (simpleGenerator_ne_zero H Δ μ)]
    trivial

/-- Every simple raising operator kills the highest vector in the simple quotient. -/
theorem simpleGenerator_raising_zero (i : Δ.support) :
    UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i) •
      simpleGenerator H Δ μ = 0 := by
  let e : nPos H Δ := ⟨(generatorBasis H Δ).e i,
    LieSubalgebra.subset_lieSpan (Set.mem_range_self i)⟩
  change UniversalEnvelopingAlgebra.ι K (e : L) •
    (maximalSubmodule H Δ μ).mkQ (generator H Δ μ) = 0
  rw [← map_smul, HighestWeightQuotient.positive_generator, map_zero]

/-- Every simple raising operator is locally nilpotent on the simple quotient. -/
theorem simpleQuotient_raising_locallyNilpotent
    (i : Δ.support) (m : SimpleQuotient H Δ μ) :
    ∃ n : ℕ, UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i) ^ n • m = 0 := by
  let : IsSimpleModule (UniversalEnvelopingAlgebra K L) (SimpleQuotient H Δ μ) :=
    simpleQuotient_isSimple H Δ μ
  apply locallyNilpotent_of_mem_envelopingSpan _ (simple_raising_ad_nilpotent H Δ i)
    {simpleGenerator H Δ μ}
  · intro v hv
    obtain rfl := Set.mem_singleton_iff.mp hv
    exact ⟨1, by simpa only [pow_one] using simpleGenerator_raising_zero H Δ μ i⟩
  · rw [IsSimpleModule.span_singleton_eq_top _ (simpleGenerator_ne_zero H Δ μ)]
    trivial

end BGG.Verma


