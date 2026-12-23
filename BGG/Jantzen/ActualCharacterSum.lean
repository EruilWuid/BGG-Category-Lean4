import BGG.Jantzen.ActualSum
import BGG.Jantzen.PositiveWalls
import BGG.CategoryO.SubmoduleCharacter

/-! The actual Jantzen character sum with one positive global termination bound. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular IsDiscreteValuationRing
open scoped Classical
attribute [local instance] Verma.lieRingModule Verma.lieModule
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

/-- Vanishing of an actual whole layer forces vanishing of its actual weight part. -/
theorem reducedWeightFiltration_eq_bot_of_layer (ν : H →ₗ[K] K) (i : ℕ)
    (hi : reducedFiltration H Δ μ i = ⊥) : reducedWeightFiltration H Δ μ ν i = ⊥ := by
  rw [reducedWeightFiltration, hi]
  simp only [Submodule.restrictScalars_bot, Submodule.comap_bot]
  exact LinearMap.ker_eq_bot.mpr Subtype.val_injective

/-- Any two valid finite truncations of an eventually-zero sum agree. -/
theorem sum_range_eq_of_vanishing {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n m : ℕ)
    (hn : ∀ i, n ≤ i → f i = 0) (hm : ∀ i, m ≤ i → f i = 0) :
    ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range m, f i := by
  rcases le_total n m with h | h
  · exact Finset.sum_subset (Finset.range_mono h) (fun i hi hni => hn i (by simpa using hni))
  · exact (Finset.sum_subset (Finset.range_mono h) (fun i hi hmi => hm i (by simpa using hmi))).symm

/-- At any valid global bound, the true weight-dimension sum is exactly the finite positive-wall partition sum. -/
theorem actual_weight_sum_positiveWalls (ν : H →ₗ[K] K) (N : ℕ)
    (hN : ∀ i, N ≤ i → reducedFiltration H Δ μ i = ⊥) :
    (∑ i ∈ Finset.range N, finrank K (reducedWeightFiltration H Δ μ ν (i+1))) =
      ∑ a : PositiveWall H Δ μ, Verma.negativePartition H Δ
        (ν + (wallMultiplicity H Δ μ a : K) • (rootSystem H).root (wallRoot H Δ μ a)) := by
  obtain ⟨b,hb,hsum⟩ := actual_weight_sum_det H Δ μ ν
  have he : (∑ i ∈ Finset.range N, finrank K (reducedWeightFiltration H Δ μ ν (i+1))) =
      ∑ i ∈ Finset.range b, finrank K (reducedWeightFiltration H Δ μ ν (i+1)) := by
    apply sum_range_eq_of_vanishing
    · intro i hi
      rw [reducedWeightFiltration_eq_bot_of_layer H Δ μ ν (i+1) (hN _ (by omega))]
      simp
    · intro i hi
      rw [hb i hi]
      simp
  rw [he]
  apply ENat.natCast_inj.mp
  calc
    _ = addVal (LocalRing K) (weightMatrix H Δ μ (localParameter K) ν).det := hsum
    _ = _ := local_weightMatrix_addVal H Δ μ ν
    _ = _ := congrArg (fun n : ℕ => (n : ℕ∞)) (root_factor_sum_positiveWalls H Δ μ ν)

/-- The character of the actual filtration layer is the dimension of its actual Verma weight part. -/
theorem reducedFiltration_character (ν : H →ₗ[K] K) (i : ℕ) :
    BGG.formalCharacter H (reducedFiltration H Δ μ i) (μ+ν) =
      (finrank K (reducedWeightFiltration H Δ μ ν i) : ℤ) :=
  BGG.formalCharacter_submodule_weightSpace H (reducedFiltration H Δ μ i) (μ+ν)

/-- A reflected Verma character supplies exactly the wall partition contribution. -/
theorem wallReflected_character (ν : H →ₗ[K] K) (a : PositiveWall H Δ μ) :
    Verma.formalCharacter H Δ (wallReflectedWeight H Δ μ a) (μ+ν) =
      (Verma.negativePartition H Δ
        (ν + (wallMultiplicity H Δ μ a : K) • (rootSystem H).root (wallRoot H Δ μ a)) : ℤ) := by
  unfold Verma.formalCharacter
  rw [Verma.character_formula, wallReflectedWeight_eq]
  congr 2
  abel

/-- The actual Jantzen sum formula for formal characters, at any valid global termination bound. -/
theorem actual_character_sum_of_bound (N : ℕ)
    (hN : ∀ i, N ≤ i → reducedFiltration H Δ μ i = ⊥) :
    (∑ i ∈ Finset.range N, BGG.formalCharacter H (reducedFiltration H Δ μ (i+1))) =
      ∑ a : PositiveWall H Δ μ, Verma.formalCharacter H Δ (wallReflectedWeight H Δ μ a) := by
  funext χ
  have hχ : μ + (χ-μ) = χ := by abel
  rw [← hχ]
  simp only [Finset.sum_apply, reducedFiltration_character, wallReflected_character]
  exact_mod_cast actual_weight_sum_positiveWalls H Δ μ (χ-μ) N hN

/-- One strictly positive global bound terminates the actual filtration and realizes its full character sum. -/
theorem actual_character_sum :
    ∃ N : ℕ, 0 < N ∧
      (∀ i, N ≤ i → reducedFiltration H Δ μ i = ⊥) ∧
      (∑ i ∈ Finset.range N, BGG.formalCharacter H (reducedFiltration H Δ μ (i+1))) =
        ∑ a : PositiveWall H Δ μ, Verma.formalCharacter H Δ (wallReflectedWeight H Δ μ a) := by
  obtain ⟨b,hb⟩ := reducedFiltration_eventually_bot H Δ μ
  let N := max b 1
  have hN : ∀ i, N ≤ i → reducedFiltration H Δ μ i = ⊥ :=
    fun i hi => hb i ((le_max_left b 1).trans hi)
  exact ⟨N,by dsimp [N]; omega,hN,actual_character_sum_of_bound H Δ μ N hN⟩

end BGG.Jantzen.Deformation
