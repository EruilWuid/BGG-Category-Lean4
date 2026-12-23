import BGG.Center.VermaCharacter
import BGG.CategoryO.Simple

/-! Scalar central characters on irreducible objects of O. -/
noncomputable section
namespace BGG.Center
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The irreducible highest-weight quotient has the character of its Verma cover. -/
theorem central_smul_simpleQuotient (μ : H →ₗ[K] K)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L))
    (v : Verma.SimpleQuotient H Δ μ) :
    z.val • v = centralCharacter H Δ μ z • v :=
  central_smul_of_surjective H Δ μ (Verma.maximalSubmodule H Δ μ).mkQ
    (Verma.maximalSubmodule H Δ μ).mkQ_surjective z v

variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- A specified highest-weight classification transports the central action. -/
theorem central_smul_of_simpleQuotient_equiv (μ : H →ₗ[K] K)
    (e : M ≃ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ μ)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) (v : M) :
    z.val • v = centralCharacter H Δ μ z • v := by
  apply e.injective
  rw [map_smul]
  exact (central_smul_simpleQuotient H Δ μ z (e v)).trans
    ((e.restrictScalars K).map_smul _ _).symm

/-- Every simple object of O has a unique scalar central character. -/
theorem existsUnique_centralCharacter (hO : IsInCategoryO K L H (nPos H Δ) M)
    [IsSimpleModule (UniversalEnvelopingAlgebra K L) M] :
    ∃! χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K,
      ∀ z (v : M), z.val • v = χ z • v := by
  obtain ⟨μ, ⟨e⟩⟩ := hO.exists_simpleQuotient_equiv H Δ
  refine ⟨centralCharacter H Δ μ, central_smul_of_simpleQuotient_equiv H Δ μ e, ?_⟩
  intro χ hχ
  have hv : e.symm (Verma.simpleGenerator H Δ μ) ≠ 0 := by
    intro hz
    apply Verma.simpleGenerator_ne_zero H Δ μ
    have he := congrArg e hz
    simpa using he
  ext z
  apply smul_left_injective K hv
  exact (hχ z _).symm.trans (central_smul_of_simpleQuotient_equiv H Δ μ e z _)

end BGG.Center

