import BGG.CategoryO.CharacterLattice

noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing

/-- The uniquely determined finite multiplicity vector of an object of O. -/
def characterMultiplicity (hO : IsInCategoryO K L H (nPos H Δ) M) :
    (H →ₗ[K] K) →₀ ℤ :=
  (simpleCharacterBasis H Δ).repr ⟨formalCharacter H M,
    hO.formalCharacter_mem_characterLattice H Δ⟩

/-- Any irreducible character expansion computes the same multiplicity vector. -/
theorem characterMultiplicity_eq_list_sum (hO : IsInCategoryO K L H (nPos H Δ) M)
    (weights : List (H →ₗ[K] K))
    (hw : formalCharacter H M = (weights.map (Verma.simpleFormalCharacter H Δ)).sum) :
    characterMultiplicity H Δ hO =
      (weights.map (fun μ => Finsupp.single μ (1 : ℤ))).sum := by
  have he : (⟨formalCharacter H M, hO.formalCharacter_mem_characterLattice H Δ⟩ :
      characterLattice H Δ) = (weights.map (simpleCharacterBasis H Δ)).sum := by
    apply Subtype.ext
    change formalCharacter H M = (characterLattice H Δ).subtype _
    rw [map_list_sum, List.map_map]
    simpa only [Function.comp_def, Submodule.subtype_apply, simpleCharacterBasis_val] using hw
  unfold characterMultiplicity
  rw [he, map_list_sum, List.map_map]
  simp only [Function.comp_def, Basis.repr_self]

/-- Composition multiplicities obtained from characters are nonnegative integers. -/
theorem characterMultiplicity_nonneg (hO : IsInCategoryO K L H (nPos H Δ) M)
    (μ : H →ₗ[K] K) : 0 ≤ characterMultiplicity H Δ hO μ := by
  classical
  obtain ⟨weights, hw⟩ := hO.exists_simple_character_expansion H Δ
  rw [characterMultiplicity_eq_list_sum H Δ hO weights hw]
  clear hw
  induction weights with
  | nil => simp
  | cons ν ws ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
    exact add_nonneg (by simp [Finsupp.single_apply]; split_ifs <;> norm_num) ih

/-- The multiplicity vector is additive on submodule-quotient sequences. -/
theorem characterMultiplicity_submodule_add_quotient
    (hO : IsInCategoryO K L H (nPos H Δ) M)
    (Q : Submodule (UniversalEnvelopingAlgebra K L) M) :
    characterMultiplicity H Δ hO =
      characterMultiplicity H Δ (hO.submodule Q) +
      characterMultiplicity H Δ (hO.quotient Q) := by
  unfold characterMultiplicity
  rw [← map_add]
  congr 1
  apply Subtype.ext
  exact hO.formalCharacter_submodule_add_quotient H Δ Q

/-- An irreducible object has its own highest weight with multiplicity one. -/
theorem characterMultiplicity_simple (μ : H →ₗ[K] K) :
    characterMultiplicity H Δ (Verma.simpleQuotient_isInCategoryO H Δ μ) =
      Finsupp.single μ (1 : ℤ) := by
  simpa only [List.map_singleton, List.sum_singleton] using
    (characterMultiplicity_eq_list_sum H Δ
      (Verma.simpleQuotient_isInCategoryO H Δ μ) [μ] (by
        simp only [List.map_singleton, List.sum_singleton]
        rfl))

end BGG



