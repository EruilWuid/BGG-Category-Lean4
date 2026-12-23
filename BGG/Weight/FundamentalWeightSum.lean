import BGG.Center.DominantShift

/-! A dominant integral weight is a finite sum of fundamental weights, with repetitions. -/
noncomputable section
namespace BGG.Weight

open LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Center
open scoped Classical

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "ω" => fundamentalWeight H Δ
local notation "Wt" => H →ₗ[K] K

/-- The labels in the tensor construction are themselves dominant integral. -/
theorem fundamentalWeight_dominantIntegral (i : Δ.support) : DominantIntegral H Δ (ω i) := by
  intro j
  by_cases hij : i = j
  · exact ⟨1,by simp [hij]⟩
  · exact ⟨0,by simp [hij]⟩

/-- Sum of the fundamental highest weights in a tensor word. -/
def fundamentalWordWeight (a : List Δ.support) : Wt := (a.map (ω)).sum

@[simp] theorem fundamentalWordWeight_nil : fundamentalWordWeight H Δ [] = 0 := rfl

@[simp] theorem fundamentalWordWeight_cons (i : Δ.support) (a : List Δ.support) :
    fundamentalWordWeight H Δ (i::a) = ω i + fundamentalWordWeight H Δ a := by
  simp [fundamentalWordWeight]

/-- The multiplicity of each simple-root index in the word is its coroot coordinate. -/
theorem fundamentalWordWeight_coroot (a : List Δ.support) (i : Δ.support) :
    fundamentalWordWeight H Δ a ((generatorBasis H Δ).h' i) = (a.count i : K) := by
  induction a with
  | nil => simp
  | cons j a ih =>
    by_cases hj : j = i
    · simp [hj,LinearMap.add_apply,ih,add_comm]
    · simp [hj,LinearMap.add_apply,ih]

/-- A prescribed natural multiplicity at every simple root can be realized by a list. -/
theorem exists_fundamentalWord_counts (n : Δ.support → ℕ) :
    ∃ a : List Δ.support, ∀ i, a.count i = n i := by
  have aux (s : Finset Δ.support) :
      ∃ a : List Δ.support, ∀ i, a.count i = if i ∈ s then n i else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[],by simp⟩
    | @insert j s hj ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨List.replicate (n j) j ++ a,?_⟩
      intro i
      rw [List.count_append,ha]
      by_cases he : i = j
      · subst i
        simp [hj]
      · simp [he,Ne.symm he,List.count_replicate]
  simpa only [Finset.mem_univ,ite_true] using aux Finset.univ

/-- Dominant integral weights are precisely the weights of finite words of
fundamental modules. The empty word accounts for the zero weight. -/
theorem dominantIntegral_iff_fundamentalWord (lam : Wt) :
    DominantIntegral H Δ lam ↔ ∃ a : List Δ.support, fundamentalWordWeight H Δ a = lam := by
  constructor
  · intro h
    choose n hn using h
    obtain ⟨a,ha⟩ := exists_fundamentalWord_counts H Δ n
    refine ⟨a,(cartanBasis H Δ).ext ?_⟩
    intro i
    rw [cartanBasis_apply,fundamentalWordWeight_coroot,ha,hn]
  · rintro ⟨a,rfl⟩ i
    exact ⟨a.count i,fundamentalWordWeight_coroot H Δ a i⟩

end BGG.Weight
