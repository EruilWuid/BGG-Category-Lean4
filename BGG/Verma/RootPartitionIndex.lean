import BGG.Verma.PartitionDegree
import BGG.Verma.IntegralRootEmbedding

/-! The actual PBW negative-root index is in bijection with the positive roots. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local instance rootIndexNeg : InvolutiveNeg H.root := (rootSystem H).indexNeg

/-- The positive combination map is the ordinary finite sum on this finite base. -/
theorem positiveCombination_eq_finite_sum (c : Δ.support →₀ ℕ) :
    positiveCombination (k:=K) (fun i : Δ.support => (rootSystem H).root i) c =
      ∑ i, (c i : K) • (rootSystem H).root i := by
  simp [positiveCombination, Finsupp.linearCombination_apply, Finsupp.sum_fintype]

/-- Every actual negative-root basis weight has a negative root index. -/
theorem negativeRoot_not_isPos (a : NegativeRoot H Δ) : ¬ Δ.IsPos a.val := by
  intro ha
  obtain ⟨n,hn,he⟩ := a.property
  have h₁ := weightLE_of_sub_eq_nat_root H Δ a.val ha 1
    (μ:=0) (lam:=(rootSystem H).root a.val) (by simp)
  have h₂ : WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i)
      ((rootSystem H).root a.val) 0 := by
    refine ⟨Finsupp.equivFunOnFinite.symm n, ?_⟩
    rw [positiveCombination_eq_finite_sum, he]
    simp [negativeCombination, Nat.cast_smul_eq_nsmul]
  exact (rootSystem H).ne_zero a.val (weightLE_antisymm Δ.linearIndepOn_root h₁ h₂).symm

/-- A positive root has its negative in the actual negative-root basis index set. -/
theorem neg_positive_mem_negativeRoot (a : H.root) (ha : Δ.IsPos a) :
    ∃ n : Δ.support → ℕ, n ≠ 0 ∧
      (rootSystem H).root (-a) = negativeCombination H Δ n := by
  obtain ⟨c,hc⟩ := positive_root_combination H Δ a ha
  refine ⟨fun i => c i, ?_, ?_⟩
  · intro hz
    have hc0 : c = 0 := by ext i; exact congrFun hz i
    exact (rootSystem H).ne_zero a (by simpa [hc0] using hc)
  · change (rootSystem H).root ((rootSystem H).reflectionPerm a a) = _
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hc,
      positiveCombination_eq_finite_sum]
    simp only [negativeCombination, Nat.cast_smul_eq_nsmul]

/-- A genuine bijection between actual negative-root basis labels and positive roots. -/
def negativeRootPositiveEquiv : NegativeRoot H Δ ≃ {a : H.root // Δ.IsPos a} where
  toFun a := ⟨-a.val, (RootPairing.Base.IsPos.neg_iff_not Δ a.val).mpr (negativeRoot_not_isPos H Δ a)⟩
  invFun a := ⟨-a.val, neg_positive_mem_negativeRoot H Δ a.val a.property⟩
  left_inv a := by apply Subtype.ext; exact neg_neg a.val
  right_inv a := by apply Subtype.ext; exact neg_neg a.val

/-- The actual finite PBW letter ordinal parametrizes positive roots, without repetition. -/
def negativeBasisPositiveEquiv : Fin (finrank K (nNeg H Δ)) ≃ {a : H.root // Δ.IsPos a} :=
  (rootBasisIndexEquiv H Δ).symm.trans (negativeRootPositiveEquiv H Δ)

/-- Under that bijection a negative PBW letter has exactly the negative positive-root weight. -/
theorem negativeRootWeight_positive_index (i : Fin (finrank K (nNeg H Δ))) :
    negativeRootWeight H Δ i = -(rootSystem H).root (negativeBasisPositiveEquiv H Δ i).val := by
  change (rootSystem H).root ((rootBasisIndexEquiv H Δ).symm i).val =
    -(rootSystem H).root ((rootSystem H).reflectionPerm
      ((rootBasisIndexEquiv H Δ).symm i).val ((rootBasisIndexEquiv H Δ).symm i).val)
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg]

/-- The PBW degree count, reindexed by actual positive roots in the book convention. -/
theorem partitionDegreeBound_eq_positive_roots (ν : H →ₗ[K] K) :
    partitionDegreeBound H Δ ν =
      ∑ a : {a : H.root // Δ.IsPos a}, ∑ r ∈ Finset.range (partitionDegreeBound H Δ ν),
        negativePartition H Δ (ν + ((r+1 : ℕ) : K) • (rootSystem H).root a.val) := by
  nth_rw 1 [partitionDegreeBound_eq_sum_partitions]
  apply Fintype.sum_equiv (negativeBasisPositiveEquiv H Δ)
  intro i
  apply Finset.sum_congr rfl
  intro r hr
  rw [negativeRootWeight_positive_index]
  simp only [smul_neg, sub_neg_eq_add, Nat.cast_smul_eq_nsmul]

end BGG.Verma
