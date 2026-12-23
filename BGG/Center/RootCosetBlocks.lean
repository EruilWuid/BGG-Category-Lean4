import BGG.Weight.RootCoset
import BGG.Center.Blocks

/-! Finite root-lattice decompositions of category O and compatibility with central components. -/
noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]



/-- The genuine U(g)-submodule corresponding to a coset of the integral root lattice. -/
def rootCosetSubmodule (q : RootCoset H) : Submodule (UniversalEnvelopingAlgebra K L) M :=
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  lieSubmoduleToEnveloping (rootCosetLieSubmodule H q)

@[simp] theorem rootCosetSubmodule_restrictScalars (q : RootCoset H) :
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  (rootCosetSubmodule (M:=M) H q).restrictScalars K = rootCosetWeightSpace H q := rfl

 theorem rootCosetSubmodule_independent : iSupIndep (rootCosetSubmodule (M:=M) H) := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  intro q
  apply (Submodule.disjoint_restrictScalars_iff K).mp
  simpa only [Submodule.restrictScalars_iSup, rootCosetSubmodule_restrictScalars] using
    rootCosetWeightSpace_independent (M:=M) H q

 theorem rootCosetSubmodule_iSup_eq_top :
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  WeightSemisimple K H M → (⨆ q, rootCosetSubmodule (M:=M) H q) = ⊤ := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  intro hM
  apply top_unique
  intro v hv
  have he := rootCosetWeightSpace_iSup_eq_top H hM
  have hv' : v ∈ ⨆ q, rootCosetWeightSpace (M:=M) H q := by rw [he]; trivial
  have hh : (⨆ q, rootCosetSubmodule (M:=M) H q).restrictScalars K =
      ⨆ q, rootCosetWeightSpace (M:=M) H q := by simp only [Submodule.restrictScalars_iSup, rootCosetSubmodule_restrictScalars]
  rw [← hh] at hv'
  exact hv'

 theorem rootCosetSubmodule_isInternal :
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  WeightSemisimple K H M →
    letI := Classical.decEq (RootCoset H)
    DirectSum.IsInternal (rootCosetSubmodule (M:=M) H) := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  intro hM
  letI := Classical.decEq (RootCoset H)
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (rootCosetSubmodule_independent H) (rootCosetSubmodule_iSup_eq_top H hM)

variable (Δ : (rootSystem H).Base)

 theorem rootCosetSubmodule_finite_support (hO : IsInCategoryO K L H (nPos H Δ) M) :
    {q | rootCosetSubmodule (M:=M) H q ≠ ⊥}.Finite := by
  let : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
  let : Module.Finite (UniversalEnvelopingAlgebra K L) M := hO.1
  let : WellFoundedGT (Submodule (UniversalEnvelopingAlgebra K L) M) := IsNoetherian.wf inferInstance
  exact WellFoundedGT.finite_ne_bot_of_iSupIndep (rootCosetSubmodule_independent H)

 theorem rootCosetSubmodule_isInCategoryO (hO : IsInCategoryO K L H (nPos H Δ) M)
    (q : RootCoset H) : IsInCategoryO K L H (nPos H Δ) (rootCosetSubmodule (M:=M) H q) := by
  let : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
  exact hO.submodule _

/-- The finite internal decomposition of an O object by genuine root-lattice cosets. -/
theorem rootCosetSubmodule_finite_decomposition (hO : IsInCategoryO K L H (nPos H Δ) M) :
    letI := Classical.decEq (RootCoset H)
    DirectSum.IsInternal (rootCosetSubmodule (M:=M) H) ∧
      {q | rootCosetSubmodule (M:=M) H q ≠ ⊥}.Finite ∧
      ∀ q, IsInCategoryO K L H (nPos H Δ) (rootCosetSubmodule (M:=M) H q) := by
  letI := Classical.decEq (RootCoset H)
  exact ⟨rootCosetSubmodule_isInternal H hO.2.1, rootCosetSubmodule_finite_support H Δ hO,
    rootCosetSubmodule_isInCategoryO H Δ hO⟩

end BGG


