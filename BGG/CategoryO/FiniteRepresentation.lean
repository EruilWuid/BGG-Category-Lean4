import BGG.Lie.FiniteRepresentationCartan
import BGG.CategoryO.Basic

/-! Every finite representation of a split semisimple Lie algebra over an
algebraically closed field is an actual object of category O. -/
noncomputable section
namespace BGG
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasTrivialRadical K L]
  (H N : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [Module.Finite K M]

theorem isInCategoryO_of_finite : IsInCategoryO K L H N M := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  refine ⟨Module.Finite.of_restrictScalars_finite K (UniversalEnvelopingAlgebra K L) M,
    FiniteRepresentation.weightSemisimple H, ?_⟩
  intro m
  infer_instance
end BGG
