import BGG.CategoryO.Multiplicity

/-! Finite equalities of actual O-characters give equalities of actual multiplicity vectors. -/
noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Compare finite sums of genuine character multiplicities using equality of genuine characters. -/
theorem characterMultiplicity_sum_eq_of_character_sum_eq
    {ι κ : Type*} [Fintype ι] [Fintype κ] (M : ι → Type*) (N : κ → Type*)
    [∀ i, AddCommGroup (M i)] [∀ j, AddCommGroup (N j)]
    [∀ i, Module K (M i)] [∀ j, Module K (N j)]
    [∀ i, Module (UniversalEnvelopingAlgebra K L) (M i)]
    [∀ j, Module (UniversalEnvelopingAlgebra K L) (N j)]
    [∀ i, IsScalarTower K (UniversalEnvelopingAlgebra K L) (M i)]
    [∀ j, IsScalarTower K (UniversalEnvelopingAlgebra K L) (N j)]
    [∀ i, SMulCommClass (UniversalEnvelopingAlgebra K L) K (M i)]
    [∀ j, SMulCommClass (UniversalEnvelopingAlgebra K L) K (N j)]
    (hM : ∀ i, IsInCategoryO K L H (nPos H Δ) (M i))
    (hN : ∀ j, IsInCategoryO K L H (nPos H Δ) (N j))
    (he : ∑ i, formalCharacter H (M i) = ∑ j, formalCharacter H (N j)) :
    ∑ i, characterMultiplicity H Δ (hM i) = ∑ j, characterMultiplicity H Δ (hN j) := by
  let m (i : ι) : characterLattice H Δ :=
    ⟨formalCharacter H (M i), (hM i).formalCharacter_mem_characterLattice H Δ⟩
  let n (j : κ) : characterLattice H Δ :=
    ⟨formalCharacter H (N j), (hN j).formalCharacter_mem_characterLattice H Δ⟩
  have hmn : ∑ i, m i = ∑ j, n j := by
    apply Subtype.ext
    change (characterLattice H Δ).subtype (∑ i, m i) =
      (characterLattice H Δ).subtype (∑ j, n j)
    simpa only [map_sum,Submodule.subtype_apply] using he
  have hc := congrArg (simpleCharacterBasis H Δ).repr hmn
  simpa only [map_sum,characterMultiplicity,m,n] using hc

end BGG
