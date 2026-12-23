import BGG.Verma.InductionFiltration
import BGG.Lie.BorelFlagCharacter
import BGG.CategoryO.StandardFiltrationDimension

/-! Inducing actual Borel character flags gives actual Verma flags via proved PBW. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The typed one-dimensional Borel character induces to the actual Verma module. -/
def inducedCharacterEquiv (μ : H →ₗ[K] K) :
    Induction.Space (V := BorelFlag.CharacterSpace H Δ μ)
      (PBW.envelopingMap (bPos H Δ).incl) ≃ₗ[UniversalEnvelopingAlgebra K L]
        Space H Δ μ := by
  letI := CharacterQuotient.characterModule (borelCharacter H Δ μ)
  letI := CharacterQuotient.characterScalarTower (borelCharacter H Δ μ)
  exact (Induction.mapEquiv (PBW.envelopingMap (bPos H Δ).incl)
    (BorelFlag.characterEquiv H Δ μ)).trans (inducedBorelEquiv H Δ μ)

variable {V : Type*} [AddCommGroup V] [Module K V]
  [Module (UniversalEnvelopingAlgebra K (bPos H Δ)) V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (bPos H Δ)) V]

/-- The induced actual chain has Verma modules as actual successive quotients. -/
def induceBorelFiltration
    (F : BGG.StandardFiltration (A := UniversalEnvelopingAlgebra K (bPos H Δ))
      (BorelFlag.CharacterSpace H Δ) V) :
    BGG.StandardFiltration (A := UniversalEnvelopingAlgebra K L) (Space H Δ)
      (Induction.Space (V := V) (PBW.envelopingMap (bPos H Δ).incl)) :=
  (F.induce (PBW.envelopingMap (nNeg H Δ).incl)
    (PBW.envelopingMap (bPos H Δ).incl)
    (Enveloping.negativeBorelPBWEquiv H Δ)
    (Enveloping.negativeBorelPBWEquiv_tmul H Δ)).relabel id
      (inducedCharacterEquiv H Δ)

@[simp] theorem induceBorelFiltration_length
    (F : BGG.StandardFiltration (A := UniversalEnvelopingAlgebra K (bPos H Δ))
      (BorelFlag.CharacterSpace H Δ) V) :
    (induceBorelFiltration H Δ F).length = F.length := rfl

@[simp] theorem induceBorelFiltration_multiplicity
    (F : BGG.StandardFiltration (A := UniversalEnvelopingAlgebra K (bPos H Δ))
      (BorelFlag.CharacterSpace H Δ) V) (μ : H →ₗ[K] K) :
    (induceBorelFiltration H Δ F).multiplicity μ = F.multiplicity μ := rfl

/-- A finite Borel weight module produces an actual Verma flag, with its number
of factors equal to the dimension of the original Borel module. -/
theorem exists_inducedVermaFiltration [Module.Finite K V]
    [SMulCommClass (UniversalEnvelopingAlgebra K (bPos H Δ)) K V]
    (hw : BorelFlag.HasEnvelopingWeights H Δ (M := V)) :
    ∃ F : BGG.StandardFiltration (A := UniversalEnvelopingAlgebra K L) (Space H Δ)
      (Induction.Space (V := V) (PBW.envelopingMap (bPos H Δ).incl)),
      F.length = Module.finrank K V := by
  obtain ⟨F⟩ := BorelFlag.exists_standardFiltration H Δ hw
  refine ⟨induceBorelFiltration H Δ F, ?_⟩
  rw [induceBorelFiltration_length]
  apply F.length_eq_finrank_of_one_dimensional
  intro μ
  change Module.finrank K K = 1
  exact Module.finrank_self K
/-- The actual Verma flag of an induced finite Borel weight module has exactly
the Cartan weight multiplicities of its inducing module. -/
theorem exists_inducedVermaFiltration_with_multiplicities [Module.Finite K V]
    [SMulCommClass (UniversalEnvelopingAlgebra K (bPos H Δ)) K V]
    (hw : BorelFlag.HasEnvelopingWeights H Δ (M := V)) :
    ∃ F : BGG.StandardFiltration (A := UniversalEnvelopingAlgebra K L) (Space H Δ)
      (Induction.Space (V := V) (PBW.envelopingMap (bPos H Δ).incl)),
      F.length = Module.finrank K V ∧
      ∀ μ, F.multiplicity μ = BorelFlag.cartanCharacter H Δ V μ := by
  obtain ⟨F⟩ := BorelFlag.exists_standardFiltration H Δ hw
  refine ⟨induceBorelFiltration H Δ F, ?_, ?_⟩
  · rw [induceBorelFiltration_length]
    apply F.length_eq_finrank_of_one_dimensional
    intro μ
    change Module.finrank K K = 1
    exact Module.finrank_self K
  · intro μ
    rw [induceBorelFiltration_multiplicity]
    exact BorelFlag.multiplicity_eq_cartanCharacter H Δ F hw μ
end BGG.Verma