import BGG.CategoryO.CharacterExpansion
import BGG.Center.SimpleCharacter

/-! Finite irreducible expansions preserving a specified scalar central character. -/
noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Center
universe uK uL uM
variable {K : Type uK} {L : Type uL} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

theorem IsInCategoryO.exists_simple_character_sum_central
    {M : Type uM} [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
    (hO : IsInCategoryO K L H (nPos H Δ) M)
    (ψ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (hψ : ∀ z (v : M), z.val • v = ψ z • v) :
    ∃ weights : List (H →ₗ[K] K),
      formalCharacter H M = (weights.map (Verma.simpleFormalCharacter H Δ)).sum ∧
      ∀ μ ∈ weights, centralCharacter H Δ μ = ψ := by
  let : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
  have aux : ∀ {N : Type uM} [AddCommGroup N] [Module (UniversalEnvelopingAlgebra K L) N],
      IsFiniteLength (UniversalEnvelopingAlgebra K L) N →
      ∀ [Module K N] [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
        [SMulCommClass (UniversalEnvelopingAlgebra K L) K N],
      IsInCategoryO K L H (nPos H Δ) N →
      (∀ z (v : N), z.val • v = ψ z • v) →
      ∃ weights : List (H →ₗ[K] K),
        formalCharacter H N = (weights.map (Verma.simpleFormalCharacter H Δ)).sum ∧
        ∀ μ ∈ weights, centralCharacter H Δ μ = ψ := by
    intro N _ _ hN
    induction hN with
    | of_subsingleton =>
      intro _ _ _ hN hc
      exact ⟨[], (hN.formalCharacter_eq_zero_iff H Δ).mpr inferInstance, by simp⟩
    | @of_simple_quotient N _ _ Q _ hQ ih =>
      intro _ _ _ hN hc
      have hcQ : ∀ z (v : Q), z.val • v = ψ z • v :=
        fun z v => Subtype.ext (hc z v.val)
      have hcquot : ∀ z (v : N ⧸ Q), z.val • v = ψ z • v := by
        intro z v
        obtain ⟨v,rfl⟩ := Q.mkQ_surjective v
        rw [←map_smul, hc z v, Q.mkQ.map_smul_of_tower]
      obtain ⟨weights, hw, hcw⟩ := ih (IsInCategoryO.submodule hN Q) hcQ
      obtain ⟨μ, ⟨e⟩⟩ := (IsInCategoryO.quotient hN Q).exists_simpleQuotient_equiv H Δ
      have hcμ : centralCharacter H Δ μ = ψ := by
        ext z
        have hv : e.symm (Verma.simpleGenerator H Δ μ) ≠ 0 :=
          by
            intro hz
            apply Verma.simpleGenerator_ne_zero H Δ μ
            exact e.symm.injective (hz.trans (map_zero e.symm).symm)
        apply smul_left_injective K hv
        exact (central_smul_of_simpleQuotient_equiv H Δ μ e z _).symm.trans (hcquot z _)
      refine ⟨weights ++ [μ], ?_, ?_⟩
      · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        rw [←hw, IsInCategoryO.formalCharacter_submodule_add_quotient H Δ hN Q,
          formalCharacter_eq_of_equiv e]
        rfl
      · intro ν hν
        rcases List.mem_append.mp hν with hwν | heν
        · exact hcw ν hwν
        · simpa only [List.mem_singleton.mp heν] using hcμ
  exact aux (hO.isFiniteLength H Δ) hO hψ

/-- Every irreducible term in a Verma character expansion has the same central character. -/
theorem Verma.exists_simple_character_sum_central (μ : H →ₗ[K] K) :
    ∃ weights : List (H →ₗ[K] K),
      Verma.formalCharacter H Δ μ = (weights.map (Verma.simpleFormalCharacter H Δ)).sum ∧
      ∀ ν ∈ weights, centralCharacter H Δ ν = centralCharacter H Δ μ := by
  exact (Verma.isInCategoryO H Δ μ).exists_simple_character_sum_central H Δ
    (centralCharacter H Δ μ) (central_smul H Δ μ)

end BGG

