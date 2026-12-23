import BGG.Jantzen.RootValuation

/-! The finite positive walls of a highest weight and their actual reflected Verma contributions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

/-- The positive-root walls through the highest weight; this finite index depends only on mu. -/
abbrev PositiveWall := {a : {a : H.root // Δ.IsPos a} //
  ∃ n : ℕ, 0 < n ∧ (μ + Center.rho H Δ) ((rootSystem H).coroot a.val) = (n : K)}

/-- The actual positive root of a wall. -/
def wallRoot (a : PositiveWall H Δ μ) : H.root := a.val.val

/-- The positive integer uniquely specified by the actual shifted coroot value. -/
def wallMultiplicity (a : PositiveWall H Δ μ) : ℕ := a.property.choose

theorem wallMultiplicity_pos (a : PositiveWall H Δ μ) : 0 < wallMultiplicity H Δ μ a :=
  a.property.choose_spec.1

theorem wallMultiplicity_value (a : PositiveWall H Δ μ) :
    (μ + Center.rho H Δ) ((rootSystem H).coroot (wallRoot H Δ μ a)) =
      (wallMultiplicity H Δ μ a : K) := a.property.choose_spec.2

/-- The actual root-reflected highest weight in the Jantzen sum. -/
def wallReflectedWeight (a : PositiveWall H Δ μ) : H →ₗ[K] K :=
  Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) (wallRoot H Δ μ a)) μ

theorem wallReflectedWeight_eq (a : PositiveWall H Δ μ) :
    wallReflectedWeight H Δ μ a = μ - (wallMultiplicity H Δ μ a : K) •
      (rootSystem H).root (wallRoot H Δ μ a) := by
  rw [wallReflectedWeight, Verma.rootDotWeight_eq, wallMultiplicity_value]

/-- The partition contribution is zero beyond the actual PBW degree bound, for every positive root. -/
theorem positiveRoot_partition_zero (ν : H →ₗ[K] K) (a : {a : H.root // Δ.IsPos a})
    (n : ℕ) (hn : Verma.partitionDegreeBound H Δ ν < n) :
    Verma.negativePartition H Δ (ν + (n : K) • (rootSystem H).root a.val) = 0 := by
  let j := (Verma.negativeBasisPositiveEquiv H Δ).symm a
  have he := Verma.negativePartition_shift_eq_zero_of_bound H Δ ν j n hn
  rw [Verma.negativeRootWeight_positive_index] at he
  simp only [j, Equiv.apply_symm_apply, smul_neg, sub_neg_eq_add, Nat.cast_smul_eq_nsmul] at he ⊢
  exact he

/-- At a fixed positive root, the truncated factor sum is its unique positive-wall partition contribution. -/
theorem root_factor_sum (ν : H →ₗ[K] K) (a : {a : H.root // Δ.IsPos a}) :
    (∑ r : Fin (Verma.partitionDegreeBound H Δ ν),
      if (μ + Center.rho H Δ) ((rootSystem H).coroot a.val) = ((r.val+1 : ℕ) : K)
      then Verma.negativePartition H Δ (ν + ((r.val+1 : ℕ) : K) • (rootSystem H).root a.val) else 0) =
    if h : ∃ n : ℕ, 0 < n ∧ (μ + Center.rho H Δ) ((rootSystem H).coroot a.val) = (n : K)
    then Verma.negativePartition H Δ
      (ν + (wallMultiplicity H Δ μ ⟨a,h⟩ : K) • (rootSystem H).root a.val) else 0 := by
  split_ifs with h
  · let n := wallMultiplicity H Δ μ ⟨a,h⟩
    have hn : 0 < n := wallMultiplicity_pos H Δ μ ⟨a,h⟩
    have hv : (μ + Center.rho H Δ) ((rootSystem H).coroot a.val) = (n : K) :=
      wallMultiplicity_value H Δ μ ⟨a,h⟩
    by_cases hb : n ≤ Verma.partitionDegreeBound H Δ ν
    · let r : Fin (Verma.partitionDegreeBound H Δ ν) := ⟨n-1,by omega⟩
      rw [Finset.sum_eq_single r]
      · have hr : r.val+1 = n := by dsimp [r]; omega
        rw [hr, if_pos hv]
      · intro j hj hne
        have hh : (μ + Center.rho H Δ) ((rootSystem H).coroot a.val) ≠ ((j.val+1:ℕ):K) := by
          intro hjv
          have hjn : n = j.val+1 := Nat.cast_injective (hv.symm.trans hjv)
          apply hne
          apply Fin.ext
          dsimp [r]
          omega
        simp only [hh, ite_false]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    · rw [positiveRoot_partition_zero H Δ ν a n (by omega)]
      apply Finset.sum_eq_zero
      intro j hj
      have hh : (μ + Center.rho H Δ) ((rootSystem H).coroot a.val) ≠ ((j.val+1:ℕ):K) := by
        intro hjv
        have hjn : n = j.val+1 := Nat.cast_injective (hv.symm.trans hjv)
        have := j.isLt
        omega
      simp only [hh, ite_false]
  · apply Finset.sum_eq_zero
    intro j hj
    have hh : (μ + Center.rho H Δ) ((rootSystem H).coroot a.val) ≠ ((j.val+1:ℕ):K) :=
      fun he => h ⟨j.val+1,by omega,he⟩
    simp only [hh, ite_false]


/-- The whole degree-bounded factor sum is the sum over a finite wall set depending only on mu. -/
theorem root_factor_sum_positiveWalls (ν : H →ₗ[K] K) :
    (∑ i : Center.RootFactorIndex H Δ ν,
      if (μ + Center.rho H Δ) ((rootSystem H).coroot i.1.val) = ((i.2.val+1 : ℕ) : K)
      then Center.rootFactorExponent H Δ ν i else 0) =
    ∑ a : PositiveWall H Δ μ, Verma.negativePartition H Δ
      (ν + (wallMultiplicity H Δ μ a : K) • (rootSystem H).root (wallRoot H Δ μ a)) := by
  rw [Fintype.sum_prod_type]
  simp only [Center.rootFactorExponent]
  simp_rw [root_factor_sum]
  let p := fun a : {a : H.root // Δ.IsPos a} =>
    ∃ n : ℕ, 0 < n ∧ (μ + Center.rho H Δ) ((rootSystem H).coroot a.val) = (n : K)
  let f := fun a : {a : H.root // Δ.IsPos a} =>
    if h : p a then Verma.negativePartition H Δ
      (ν + (wallMultiplicity H Δ μ ⟨a,h⟩ : K) • (rootSystem H).root a.val) else 0
  change (∑ a, f a) = _
  rw [← Fintype.sum_subtype_add_sum_subtype p f]
  have hz : ∑ a : {a // ¬ p a}, f a.val = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    simp only [f, dif_neg a.property]
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [f, dif_pos a.property]
  rfl

end BGG.Jantzen.Deformation




