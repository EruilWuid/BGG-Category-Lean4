import BGG.CategoryO.HighestWeightDuality

noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] lieRingModule lieModule simpleLieRingModule simpleLieModule
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
  (μ : H →ₗ[K] K)

/-- The canonical socle in the restricted dual Verma module is the transpose
image of the quotient map to the irreducible highest-weight quotient. -/
def dualSocle :
    letI := τ.dualLieRingModule (M := Space H Δ μ)
    letI := τ.dualLieModule (M := Space H Δ μ)
    LieSubmodule K L (τ.weightDualSubmodule (M := Space H Δ μ) H (adjoint_weightSemisimple H)) := by
  letI := τ.dualLieRingModule (M := Space H Δ μ)
  letI := τ.dualLieModule (M := Space H Δ μ)
  letI := τ.dualLieRingModule (M := SimpleQuotient H Δ μ)
  letI := τ.dualLieModule (M := SimpleQuotient H Δ μ)
  exact (τ.weightDualMap H (adjoint_weightSemisimple H)
    (envelopingLinearMapToLie (maximalSubmodule H Δ μ).mkQ)).range

include hτ in
 theorem dualSocle_annihilator :
    letI := τ.dualLieRingModule (M := Space H Δ μ)
    letI := τ.dualLieModule (M := Space H Δ μ)
    τ.restrictedAnnihilator H (adjoint_weightSemisimple H) (dualSocle H Δ τ μ) =
      envelopingSubmoduleToLie (maximalSubmodule H Δ μ) := by
  letI := τ.dualLieRingModule (M := Space H Δ μ)
  letI := τ.dualLieModule (M := Space H Δ μ)
  rw [dualSocle, τ.restrictedAnnihilator_range H (adjoint_weightSemisimple H) hτ
    (simpleQuotient_isInCategoryO H Δ μ).2.1]
  ext m
  exact Submodule.Quotient.mk_eq_zero (maximalSubmodule H Δ μ)

include hτ in
 theorem dualSocle_ne_bot :
    letI := τ.dualLieRingModule (M := Space H Δ μ)
    letI := τ.dualLieModule (M := Space H Δ μ)
    dualSocle H Δ τ μ ≠ ⊥ := by
  letI := τ.dualLieRingModule (M := Space H Δ μ)
  letI := τ.dualLieModule (M := Space H Δ μ)
  intro hz
  have ha := dualSocle_annihilator H Δ τ hτ μ
  rw [hz, τ.restrictedAnnihilator_bot] at ha
  apply (maximalSubmodule_isCoatom H Δ μ).ne_top
  ext m
  exact Iff.symm (show m ∈ (⊤ : LieSubmodule K L (Space H Δ μ)) ↔
    m ∈ envelopingSubmoduleToLie (maximalSubmodule H Δ μ) from SetLike.ext_iff.mp ha m)

include hτ in
/-- Every nonzero submodule of the restricted dual Verma contains the canonical socle. -/
theorem dualSocle_le_of_ne_bot :
    letI := τ.dualLieRingModule (M := Space H Δ μ)
    letI := τ.dualLieModule (M := Space H Δ μ)
    ∀ S : LieSubmodule K L (τ.weightDualSubmodule (M := Space H Δ μ) H (adjoint_weightSemisimple H)),
      S ≠ ⊥ → dualSocle H Δ τ μ ≤ S := by
  letI := τ.dualLieRingModule (M := Space H Δ μ)
  letI := τ.dualLieModule (M := Space H Δ μ)
  letI : ∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace (Space H Δ μ) χ) :=
    (isInCategoryO H Δ μ).weightSpace_finite H Δ
  intro S hS
  apply (τ.restrictedAnnihilator_le_iff H (adjoint_weightSemisimple H) hτ (weightSemisimple H Δ μ) S (dualSocle H Δ τ μ)).mp
  rw [dualSocle_annihilator H Δ τ hτ μ]
  let A := τ.restrictedAnnihilator H (adjoint_weightSemisimple H) S
  have hA : A ≠ ⊤ := by
    intro hz
    apply hS
    apply (τ.restrictedAnnihilatorOrderEmbedding H (adjoint_weightSemisimple H) hτ
      (weightSemisimple H Δ μ)).injective
    change A = τ.restrictedAnnihilator H (adjoint_weightSemisimple H) ⊥
    simpa only [τ.restrictedAnnihilator_bot] using hz
  have hp : lieSubmoduleToEnveloping A ≠ ⊤ := by
    intro hz
    apply hA
    ext m
    exact SetLike.ext_iff.mp hz m
  exact (show lieSubmoduleToEnveloping A ≤ maximalSubmodule H Δ μ from le_sSup hp)

include hτ in
/-- The restricted dual Verma has exactly one simple Lie submodule. -/
theorem dualVerma_existsUnique_simpleSubmodule :
    letI := τ.dualLieRingModule (M := Space H Δ μ)
    letI := τ.dualLieModule (M := Space H Δ μ)
    ∃! S : LieSubmodule K L (τ.weightDualSubmodule (M := Space H Δ μ) H (adjoint_weightSemisimple H)),
      IsAtom S := by
  letI := τ.dualLieRingModule (M := Space H Δ μ)
  letI := τ.dualLieModule (M := Space H Δ μ)
  have hn := dualSocle_ne_bot H Δ τ hτ μ
  have ha : IsAtom (dualSocle H Δ τ μ) := by
    refine ⟨hn, ?_⟩
    intro S hS
    by_contra hs
    exact (not_le_of_gt hS) (dualSocle_le_of_ne_bot H Δ τ hτ μ S hs)
  refine ⟨dualSocle H Δ τ μ, ha, ?_⟩
  intro S hs
  exact ((hs.le_iff_eq hn).mp (dualSocle_le_of_ne_bot H Δ τ hτ μ S hs.ne_bot)).symm



include hτ in
/-- The unique socle is also a unique simple enveloping-algebra submodule. -/
theorem dualVerma_existsUnique_simpleEnvelopingSubmodule :
    letI := τ.dualLieRingModule (M := Space H Δ μ)
    letI := τ.dualLieModule (M := Space H Δ μ)
    letI := τ.weightDualEnvelopingModule (M := Space H Δ μ) H (adjoint_weightSemisimple H)
    ∃! S : Submodule (UniversalEnvelopingAlgebra K L)
        (τ.weightDualSubmodule (M := Space H Δ μ) H (adjoint_weightSemisimple H)),
      IsSimpleModule (UniversalEnvelopingAlgebra K L) S := by
  letI := τ.dualLieRingModule (M := Space H Δ μ)
  letI := τ.dualLieModule (M := Space H Δ μ)
  letI := τ.weightDualEnvelopingModule (M := Space H Δ μ) H (adjoint_weightSemisimple H)
  let e := inducedEnvelopingSubmoduleEquiv (K := K) (L := L)
    (M := τ.weightDualSubmodule (M := Space H Δ μ) H (adjoint_weightSemisimple H))
  obtain ⟨S, hS, hu⟩ := dualVerma_existsUnique_simpleSubmodule H Δ τ hτ μ
  refine ⟨e.symm S, isSimpleModule_iff_isAtom.mpr ((e.symm.isAtom_iff S).mpr hS), ?_⟩
  intro T hT
  apply e.injective
  rw [e.apply_symm_apply]
  exact hu (e T) ((e.isAtom_iff T).mpr (isSimpleModule_iff_isAtom.mp hT))
end BGG.Verma
