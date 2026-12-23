import BGG.Jantzen.GlobalLayerForms
import BGG.Jantzen.ActualCharacterSum

/-! The complete actual Jantzen filtration theorem in one public statement. -/
noncomputable section
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance] Verma.lieRingModule Verma.lieModule
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

/-- Humphreys 5.3, including actual U(g)-submodules, nondegenerate full contravariant layer forms,
the maximal first term, and one common finite bound for termination and the actual character sum. -/
theorem jantzen_filtration :
    Antitone (reducedFiltration H Δ μ) ∧
    reducedFiltration H Δ μ 0 = ⊤ ∧
    reducedFiltration H Δ μ 1 = Verma.maximalSubmodule H Δ μ ∧
    (∀ i : ℕ, ∃ C : LinearMap.BilinForm K (ActualLayer H Δ μ i),
      LinearMap.IsSymm C ∧ C.Nondegenerate ∧ IsContravariant (Chevalley.rootAntiInvolution H Δ) C) ∧
    ∃ N : ℕ, 0 < N ∧
      (∀ i, N ≤ i → reducedFiltration H Δ μ i = ⊥) ∧
      (∑ i ∈ Finset.range N, BGG.formalCharacter H (reducedFiltration H Δ μ (i+1))) =
        ∑ a : PositiveWall H Δ μ, Verma.formalCharacter H Δ (wallReflectedWeight H Δ μ a) := by
  refine ⟨reducedFiltration_antitone H Δ μ, reducedFiltration_zero H Δ μ,
    reducedFiltration_one H Δ μ, ?_, actual_character_sum H Δ μ⟩
  intro i
  obtain ⟨C,hs,hn,hc,_⟩ := exists_actualLayerForm H Δ μ i
  exact ⟨C,hs,hn,hc⟩

end BGG.Jantzen.Deformation
