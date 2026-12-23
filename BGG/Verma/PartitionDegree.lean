import BGG.Verma.ShapovalovMatrix
import BGG.Enveloping.AssociatedPolynomial
import Mathlib.Data.Finsupp.Order

/-! PBW partition degree by a genuine insertion bijection and finite double counting. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "I" => Fin (finrank K (nNeg H Δ))

/-- The actual negative-root weight of a commutative exponent vector. -/
def negativeExponentWeight : (I →₀ ℕ) →ₗ[ℕ] (H →ₗ[K] K) :=
  Finsupp.linearCombination ℕ (negativeRootWeight H Δ)

@[simp] theorem negativeExponentWeight_single (i : I) (r : ℕ) :
    negativeExponentWeight H Δ (Finsupp.single i r) = r • negativeRootWeight H Δ i := by
  simp [negativeExponentWeight]

/-- Counting letters does not change the weight of a PBW word. -/
@[simp] theorem negativeExponentWeight_word (w : List I) :
    negativeExponentWeight H Δ (wordExponent w) = negativeWordWeight H Δ w := by
  induction w with
  | nil => simp [wordExponent, negativeExponentWeight, negativeWordWeight]
  | cons i w ih =>
    have he : wordExponent (i :: w) = Finsupp.single i 1 + wordExponent w := by
      change wordExponent ([i] ++ w) = _
      rw [wordExponent_append]
      simp [wordExponent]
    rw [he, map_add, negativeExponentWeight_single, ih]
    simp [negativeWordWeight]

/-- Exponent vectors of a fixed actual negative-root weight. -/
abbrev WeightExponents (ν : H →ₗ[K] K) :=
  {a : I →₀ ℕ // negativeExponentWeight H Δ a = ν}

/-- The ordered-word/exponent equivalence restricted to actual weight fibers. -/
def weightWordsEquivExponents (ν : H →ₗ[K] K) : WeightWords H Δ ν ≃ WeightExponents H Δ ν where
  toFun w := ⟨wordExponent w.val.val, (negativeExponentWeight_word H Δ _).trans w.property⟩
  invFun a := ⟨(orderedWordEquivExponent _).symm a.val, by
    rw [← negativeExponentWeight_word]
    change negativeExponentWeight H Δ
      ((orderedWordEquivExponent _) ((orderedWordEquivExponent _).symm a.val)) = ν
    rw [Equiv.apply_symm_apply]
    exact a.property⟩
  left_inv w := by
    apply Subtype.ext
    exact (orderedWordEquivExponent _).symm_apply_apply w.val
  right_inv a := by
    apply Subtype.ext
    exact (orderedWordEquivExponent _).apply_symm_apply a.val

instance weightExponentsFintype (ν : H →ₗ[K] K) : Fintype (WeightExponents H Δ ν) :=
  Fintype.ofEquiv (WeightWords H Δ ν) (weightWordsEquivExponents H Δ ν)

/-- The pre-existing partition function counts these exponent fibers. -/
theorem negativePartition_eq_card_exponents (ν : H →ₗ[K] K) :
    negativePartition H Δ ν = Fintype.card (WeightExponents H Δ ν) := by
  change Nat.card (WeightWords H Δ ν) = _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_congr (weightWordsEquivExponents H Δ ν)

/-- Insert r copies of one negative-root letter into an exponent of the shifted weight. -/
def insertRootExponent (ν : H →ₗ[K] K) (i : I) (r : ℕ)
    (a : WeightExponents H Δ (ν - r • negativeRootWeight H Δ i)) :
    {b : WeightExponents H Δ ν // r ≤ b.val i} :=
  ⟨⟨Finsupp.single i r + a.val, by
    rw [map_add, negativeExponentWeight_single, a.property]
    abel⟩, by simp⟩

/-- Inserting copies is injective because exponent addition is cancellative. -/
theorem insertRootExponent_injective (ν : H →ₗ[K] K) (i : I) (r : ℕ) :
    Function.Injective (insertRootExponent H Δ ν i r) := by
  intro a b h
  apply Subtype.ext
  have he := congrArg (fun t => t.val.val) h
  exact add_left_cancel he

/-- Every exponent containing r copies decomposes into those copies plus a shifted exponent. -/
theorem insertRootExponent_surjective (ν : H →ₗ[K] K) (i : I) (r : ℕ) :
    Function.Surjective (insertRootExponent H Δ ν i r) := by
  intro b
  have hle : Finsupp.single i r ≤ b.val.val := Finsupp.single_le_iff.mpr b.property
  obtain ⟨a, ha⟩ := exists_add_of_le hle
  have hw : negativeExponentWeight H Δ a = ν - r • negativeRootWeight H Δ i := by
    have hb := b.val.property
    rw [ha, map_add, negativeExponentWeight_single] at hb
    exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hb)
  refine ⟨⟨a, hw⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact ha.symm

/-- Genuine insertion/removal bijection between a shifted fiber and a multiplicity threshold. -/
def rootExponentInsertionEquiv (ν : H →ₗ[K] K) (i : I) (r : ℕ) :
    WeightExponents H Δ (ν - r • negativeRootWeight H Δ i) ≃
      {b : WeightExponents H Δ ν // r ≤ b.val i} :=
  Equiv.ofBijective (insertRootExponent H Δ ν i r)
    ⟨insertRootExponent_injective H Δ ν i r, insertRootExponent_surjective H Δ ν i r⟩

/-- Each shifted partition number counts exponents whose selected multiplicity is large enough. -/
theorem negativePartition_shift_eq_card (ν : H →ₗ[K] K) (i : I) (r : ℕ) :
    negativePartition H Δ (ν - r • negativeRootWeight H Δ i) =
      Fintype.card {a : WeightExponents H Δ ν // r ≤ a.val i} := by
  rw [negativePartition_eq_card_exponents]
  exact Fintype.card_congr (rootExponentInsertionEquiv H Δ ν i r)

/-- The finite sum of lengths over the actual PBW weight fiber. -/
def partitionDegreeBound (ν : H →ₗ[K] K) : ℕ :=
  ∑ w : WeightWords H Δ ν, w.val.val.length

/-- The same sum expressed as total exponent degrees. -/
theorem partitionDegreeBound_eq_exponents (ν : H →ₗ[K] K) :
    partitionDegreeBound H Δ ν = ∑ a : WeightExponents H Δ ν, a.val.degree := by
  unfold partitionDegreeBound
  apply Fintype.sum_equiv (weightWordsEquivExponents H Δ ν)
  intro w
  exact (wordExponent_degree w.val.val).symm

/-- Every individual letter multiplicity is bounded by the total PBW length sum. -/
theorem rootExponent_le_partitionDegreeBound (ν : H →ₗ[K] K)
    (a : WeightExponents H Δ ν) (i : I) : a.val i ≤ partitionDegreeBound H Δ ν := by
  rw [partitionDegreeBound_eq_exponents]
  have hi : a.val i ≤ a.val.degree := by
    rw [Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (a.val j)) (Finset.mem_univ i)
  exact hi.trans (Finset.single_le_sum (fun b _ => Nat.zero_le b.val.degree) (Finset.mem_univ a))

/-- Beyond the finite PBW length bound there are no shifted partitions. -/
theorem negativePartition_shift_eq_zero_of_bound (ν : H →ₗ[K] K) (i : I) (r : ℕ)
    (hr : partitionDegreeBound H Δ ν < r) :
    negativePartition H Δ (ν - r • negativeRootWeight H Δ i) = 0 := by
  rw [negativePartition_shift_eq_card]
  let : IsEmpty {a : WeightExponents H Δ ν // r ≤ a.val i} :=
    ⟨fun a => (not_le_of_gt hr) (a.property.trans (rootExponent_le_partitionDegreeBound H Δ ν a.val i))⟩
  exact Fintype.card_eq_zero

/-- For each root index, the shifted partition numbers have finite support in r. -/
theorem negativePartition_shift_finite_support (ν : H →ₗ[K] K) (i : I) :
    (Function.support (fun r : ℕ => negativePartition H Δ (ν - r • negativeRootWeight H Δ i))).Finite := by
  apply (Finset.finite_toSet (Finset.range (partitionDegreeBound H Δ ν + 1))).subset
  intro r hr
  simp only [Function.mem_support] at hr
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hn
  exact hr (negativePartition_shift_eq_zero_of_bound H Δ ν i r (by omega))

/-- A nonnegative integer is the number of its positive thresholds below any valid bound. -/
theorem sum_threshold_indicator (m B : ℕ) (h : m ≤ B) :
    (∑ r ∈ Finset.range B, if r + 1 ≤ m then 1 else 0) = m := by
  have he : (Finset.range B).filter (fun r => r + 1 ≤ m) = Finset.range m := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter]
  simp only [Nat.add_one_le_iff] at he
  simp [he]

/-- The shifted partition number is a sum of multiplicity threshold indicators. -/
theorem negativePartition_shift_eq_sum (ν : H →ₗ[K] K) (i : I) (r : ℕ) :
    negativePartition H Δ (ν - r • negativeRootWeight H Δ i) =
      ∑ a : WeightExponents H Δ ν, if r ≤ a.val i then 1 else 0 := by
  rw [negativePartition_shift_eq_card, Fintype.card_subtype]
  simp

/-- Exact PBW double counting of the degree contribution of all positive root factors. -/
theorem partitionDegreeBound_eq_sum_partitions (ν : H →ₗ[K] K) :
    partitionDegreeBound H Δ ν =
      ∑ i : I, ∑ r ∈ Finset.range (partitionDegreeBound H Δ ν),
        negativePartition H Δ (ν - (r + 1) • negativeRootWeight H Δ i) := by
  simp_rw [negativePartition_shift_eq_sum]
  rw [partitionDegreeBound_eq_exponents H Δ ν]
  simp_rw [Finset.sum_comm (s := Finset.range _) (t := Finset.univ)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finsupp.degree_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  symm
  apply sum_threshold_indicator
  rw [← partitionDegreeBound_eq_exponents]
  exact rootExponent_le_partitionDegreeBound H Δ ν a i

end BGG.Verma


