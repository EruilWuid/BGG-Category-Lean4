import BGG.Verma.CompositionSupport

/-! Actual composition multiplicities detect zero objects of category O. -/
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

/-- An actual object of O with all simple multiplicities zero is the zero object. -/
theorem IsInCategoryO.subsingleton_of_characterMultiplicity_zero
    (hM : IsInCategoryO K L H (nPos H Δ) M)
    (hz : ∀ μ : H →ₗ[K] K, characterMultiplicity H Δ hM μ = 0) : Subsingleton M := by
  classical
  obtain ⟨weights,hw⟩ := hM.exists_simple_character_expansion H Δ
  have he : weights = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro μ hμ
    have hp := (characterMultiplicity_pos_iff_mem_expansion H Δ hM weights hw μ).mpr hμ
    rw [hz μ] at hp
    exact (lt_irrefl 0) hp
  apply (hM.formalCharacter_eq_zero_iff H Δ).mp
  simpa only [he,List.map_nil,List.sum_nil] using hw

end BGG
