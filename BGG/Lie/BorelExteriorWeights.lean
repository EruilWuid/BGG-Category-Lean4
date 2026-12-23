import BGG.Lie.BorelQuotient
import BGG.Lie.ExteriorPowerWeights
import BGG.Lie.WeightBasisFiber
import BGG.Verma.RootPartitionIndex
import BGG.Weight.ExteriorRootWeights

/-! Genuine Cartan weight spaces of the actual exterior powers of the Borel quotient. -/
noncomputable section
namespace BGG.Lie.BorelExteriorWeights
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Lie.BorelQuotient
open scoped Classical BigOperators
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Restrict the genuine Borel quotient action along the actual Cartan inclusion. -/
instance cartanLieRingModule : LieRingModule H (Space H Δ) :=
  LieRingModule.compLieHom (Space H Δ) (cartanInclusion H Δ)

/-- The restricted Cartan action is compatible with the scalar field. -/
instance cartanLieModule : LieModule K H (Space H Δ) :=
  LieModule.compLieHom (Space H Δ) (cartanInclusion H Δ)

/-- The actual quotient basis reindexed by the existing finite negative-root ordinals. -/
def indexedQuotientBasis : Basis (Fin (finrank K (nNeg H Δ))) K (Space H Δ) :=
  (quotientBasis H Δ).reindex (rootBasisIndexEquiv H Δ)

/-- Its eigenvalues are exactly the original negative-root weights. -/
theorem lie_indexedQuotientBasis (h : H) (i : Fin (finrank K (nNeg H Δ))) :
    ⁅h, indexedQuotientBasis H Δ i⁆ =
      negativeRootWeight H Δ i h • indexedQuotientBasis H Δ i := by
  simp only [indexedQuotientBasis, Basis.reindex_apply, negativeRootWeight]
  change ⁅cartanInclusion H Δ h, quotientBasis H Δ ((rootBasisIndexEquiv H Δ).symm i)⁆ = _
  exact lie_quotientBasis H Δ h _

/-- Fixed-cardinality subsets label a basis of the actual exterior power. -/
def exteriorBasis (n : ℕ) :
    Basis (Set.powersetCard (Fin (finrank K (nNeg H Δ))) n) K (⋀[K]^n (Space H Δ)) :=
  (indexedQuotientBasis H Δ).exteriorPower n

/-- The weight of an exterior basis vector is the sum of its distinct negative roots. -/
def exteriorWeight (n : ℕ) (s : Set.powersetCard (Fin (finrank K (nNeg H Δ))) n) :
    H →ₗ[K] K := ∑ i : Fin n,
      negativeRootWeight H Δ (Set.powersetCard.ofFinEmbEquiv.symm s i)

/-- Each actual exterior basis vector is an eigenvector of its stated weight. -/
theorem lie_exteriorBasis (n : ℕ) (h : H)
    (s : Set.powersetCard (Fin (finrank K (nNeg H Δ))) n) :
    ⁅h, exteriorBasis H Δ n s⁆ = exteriorWeight H Δ n s h • exteriorBasis H Δ n s := by
  simpa only [exteriorBasis, exteriorWeight, LinearMap.sum_apply] using
    BGG.ExteriorPowerAction.lie_exteriorBasis (indexedQuotientBasis H Δ) n h
      (fun i => negativeRootWeight H Δ i h) (lie_indexedQuotientBasis H Δ h) s

/-- The dimension of the genuine weight space is the number of matching subset labels. -/
theorem finrank_weightSpace (n : ℕ) (lam : H →ₗ[K] K) :
    finrank K (LieModule.weightSpace (⋀[K]^n (Space H Δ)) lam) =
      Fintype.card {s : Set.powersetCard (Fin (finrank K (nNeg H Δ))) n //
        (exteriorWeight H Δ n s : H → K) = lam} := by
  exact WeightBasisFiber.finrank_weightSpace (exteriorBasis H Δ n)
    (fun s => exteriorWeight H Δ n s) (lie_exteriorBasis H Δ n) lam

/-- The positive root corresponding to each actual negative-root basis label. -/
def positiveIndex : Fin (finrank K (nNeg H Δ)) ↪ H.root :=
  (BGG.Verma.negativeBasisPositiveEquiv H Δ).toEmbedding.trans
    (Function.Embedding.subtype (fun a : H.root => Δ.IsPos a))

/-- A wedge label determines a finite subset of actual positive roots. -/
def positiveSubset (n : ℕ) (s : Set.powersetCard (Fin (finrank K (nNeg H Δ))) n) :
    Finset H.root := s.val.map (positiveIndex H Δ)

theorem positiveSubset_isPos (n : ℕ)
    (s : Set.powersetCard (Fin (finrank K (nNeg H Δ))) n)
    (a : H.root) (ha : a ∈ positiveSubset H Δ n s) : Δ.IsPos a := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
  exact (BGG.Verma.negativeBasisPositiveEquiv H Δ i).property

theorem positiveSubset_card (n : ℕ)
    (s : Set.powersetCard (Fin (finrank K (nNeg H Δ))) n) :
    (positiveSubset H Δ n s).card = n := by
  simp [positiveSubset, s.property]

theorem positiveSubset_injective (n : ℕ) : Function.Injective (positiveSubset H Δ n) := by
  intro s t h
  apply Subtype.ext
  exact Finset.map_injective (positiveIndex H Δ) h

/-- Enumeration of a wedge label does not change its weight sum. -/
theorem exteriorWeight_eq_sum (n : ℕ)
    (s : Set.powersetCard (Fin (finrank K (nNeg H Δ))) n) :
    exteriorWeight H Δ n s = ∑ i ∈ s.val, negativeRootWeight H Δ i := by
  unfold exteriorWeight
  apply Finset.sum_bij (fun i _ => Set.powersetCard.ofFinEmbEquiv.symm s i)
  · intro i hi
    exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨i, rfl⟩
  · intro i hi j hj he
    exact (Set.powersetCard.ofFinEmbEquiv.symm s).injective he
  · intro j hj
    obtain ⟨i, hi⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s j).mpr hj
    exact ⟨i, Finset.mem_univ i, hi⟩
  · intro i hi
    rfl

/-- The actual exterior weight is minus the sum of its corresponding positive roots. -/
theorem exteriorWeight_eq_neg_rootSubsetSum (n : ℕ)
    (s : Set.powersetCard (Fin (finrank K (nNeg H Δ))) n) :
    exteriorWeight H Δ n s =
      -BGG.RootWords.rootSubsetSum (rootSystem H) (positiveSubset H Δ n s) := by
  rw [exteriorWeight_eq_sum]
  simp only [BGG.RootWords.rootSubsetSum, positiveSubset, Finset.sum_map]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact BGG.Verma.negativeRootWeight_positive_index H Δ i

/-- A special dot-orbit weight forces its label to be the inverse inversion set. -/
theorem positiveSubset_eq_inversions (n : ℕ)
    (w : (rootSystem H).weylGroup)
    (s : Set.powersetCard (Fin (finrank K (nNeg H Δ))) n)
    (hs : exteriorWeight H Δ n s =
      w • BGG.Center.rho H Δ - BGG.Center.rho H Δ) :
    positiveSubset H Δ n s = BGG.RootWords.inversions (rootSystem H) Δ w⁻¹ := by
  apply BGG.Weight.positive_subset_sum_rho_unique H Δ w _
    (fun a ha => positiveSubset_isPos H Δ n s a ha)
  have h := congrArg Neg.neg hs
  rw [exteriorWeight_eq_neg_rootSubsetSum, neg_neg, neg_sub] at h
  exact h

/-- The special dot-orbit weight can only occur in its Weyl-length degree. -/
theorem degree_eq_length (n : ℕ) (w : (rootSystem H).weylGroup)
    (s : Set.powersetCard (Fin (finrank K (nNeg H Δ))) n)
    (hs : exteriorWeight H Δ n s =
      w • BGG.Center.rho H Δ - BGG.Center.rho H Δ) :
    n = BGG.RootWords.length (rootSystem H) Δ w := by
  have h := congrArg Finset.card (positiveSubset_eq_inversions H Δ n w s hs)
  rw [positiveSubset_card] at h
  exact h.trans (BGG.RootWords.length_eq_card_inverse_inversions (rootSystem H) Δ w).symm

/-- Pull an inverse inversion set back to the actual negative-root label ordinals. -/
def canonicalIndices (w : (rootSystem H).weylGroup) : Finset (Fin (finrank K (nNeg H Δ))) :=
  Finset.univ.filter (fun i => positiveIndex H Δ i ∈
    BGG.RootWords.inversions (rootSystem H) Δ w⁻¹)

theorem canonicalIndices_map (w : (rootSystem H).weylGroup) :
    (canonicalIndices H Δ w).map (positiveIndex H Δ) =
      BGG.RootWords.inversions (rootSystem H) Δ w⁻¹ := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    exact (Finset.mem_filter.mp hi).2
  · intro ha
    have hp := ((BGG.RootWords.mem_inversions (rootSystem H) Δ w⁻¹ a).mp ha).1
    obtain ⟨i, hi⟩ := (BGG.Verma.negativeBasisPositiveEquiv H Δ).surjective ⟨a, hp⟩
    have he : positiveIndex H Δ i = a := congrArg Subtype.val hi
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ ha⟩, he⟩

theorem canonicalIndices_card (w : (rootSystem H).weylGroup) :
    (canonicalIndices H Δ w).card = BGG.RootWords.length (rootSystem H) Δ w := by
  have h := congrArg Finset.card (canonicalIndices_map H Δ w)
  rw [Finset.card_map] at h
  exact h.trans (BGG.RootWords.length_eq_card_inverse_inversions (rootSystem H) Δ w).symm

/-- The inverse inversion set is an actual exterior-basis label in its correct degree. -/
def canonicalLabel (w : (rootSystem H).weylGroup) :
    Set.powersetCard (Fin (finrank K (nNeg H Δ)))
      (BGG.RootWords.length (rootSystem H) Δ w) :=
  ⟨canonicalIndices H Δ w, canonicalIndices_card H Δ w⟩

theorem canonicalLabel_weight (w : (rootSystem H).weylGroup) :
    exteriorWeight H Δ _ (canonicalLabel H Δ w) =
      w • BGG.Center.rho H Δ - BGG.Center.rho H Δ := by
  rw [exteriorWeight_eq_neg_rootSubsetSum]
  change -BGG.RootWords.rootSubsetSum (rootSystem H)
    ((canonicalIndices H Δ w).map (positiveIndex H Δ)) = _
  rw [canonicalIndices_map, BGG.Weight.rootSubsetSum_inverse_inversions_rho, neg_sub]

/-- The genuine special weight space is one-dimensional exactly in the Weyl-length degree. -/
theorem finrank_special_weightSpace (n : ℕ) (w : (rootSystem H).weylGroup) :
    finrank K (LieModule.weightSpace (⋀[K]^n (Space H Δ))
      (w • BGG.Center.rho H Δ - BGG.Center.rho H Δ)) =
        if n = BGG.RootWords.length (rootSystem H) Δ w then 1 else 0 := by
  classical
  rw [finrank_weightSpace]
  let lam := w • BGG.Center.rho H Δ - BGG.Center.rho H Δ
  let F := {s : Set.powersetCard (Fin (finrank K (nNeg H Δ))) n //
    (exteriorWeight H Δ n s : H → K) = lam}
  have hweight (s : F) : exteriorWeight H Δ n s.val = lam :=
    LinearMap.ext (congrFun s.property)
  haveI : Subsingleton F := ⟨by
    intro s t
    apply Subtype.ext
    apply positiveSubset_injective H Δ n
    exact (positiveSubset_eq_inversions H Δ n w s.val (hweight s)).trans
      (positiveSubset_eq_inversions H Δ n w t.val (hweight t)).symm⟩
  by_cases hn : n = BGG.RootWords.length (rootSystem H) Δ w
  · subst n
    haveI : Nonempty F := ⟨⟨canonicalLabel H Δ w,
      congrArg (fun p : H →ₗ[K] K => (p : H → K)) (canonicalLabel_weight H Δ w)⟩⟩
    rw [if_pos rfl]; exact (Fintype.card_eq_one_iff.mpr ⟨Classical.choice (inferInstance : Nonempty F), fun _ => Subsingleton.elim _ _⟩)
  · haveI : IsEmpty F := ⟨fun s => hn (degree_eq_length H Δ n w s.val (hweight s))⟩
    simpa only [if_neg hn] using (Fintype.card_eq_zero (α := F))

end BGG.Lie.BorelExteriorWeights

