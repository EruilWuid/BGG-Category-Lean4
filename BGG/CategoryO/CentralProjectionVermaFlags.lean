import BGG.CategoryO.CentralProjectionExact
import BGG.CategoryO.StandardFiltrationExtensionSegments
import BGG.Verma.InCategoryO

noncomputable section
namespace BGG.CentralProjectionVermaFlags
open scoped Classical
open BGG.Lie.RootTriangular LieAlgebra.IsKilling BGG.Center
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

variable (μ : H →ₗ[K] K) (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) → K)

theorem matching_top : generalizedCentralSpace (M := Verma.Space H Δ μ)
    (centralCharacter H Δ μ : _ → K) = ⊤ := by
  apply top_unique
  intro v _
  change v ∈ (⨅ z, (centralAction (M := Verma.Space H Δ μ) z).maxGenEigenspace
    (centralCharacter H Δ μ z) : Submodule K _)
  rw [Submodule.mem_iInf]
  intro z
  exact Module.End.eigenspace_le_maxGenEigenspace
    (Module.End.mem_eigenspace_iff.mpr (central_smul H Δ μ z v))

theorem other_bot (h : χ ≠ (centralCharacter H Δ μ : _ → K)) :
    generalizedCentralSpace (M := Verma.Space H Δ μ) χ = ⊥ := by
  have hd := (generalizedCentralSpace_independent (K := K) (L := L)
    (M := Verma.Space H Δ μ)).pairwiseDisjoint h
  simp only [Function.onFun, matching_top H Δ μ] at hd
  simpa using hd

theorem verma_top_iff : generalizedCentralSpace (M := Verma.Space H Δ μ) χ = ⊤ ↔
    χ = (centralCharacter H Δ μ : _ → K) := by
  constructor
  · intro ht
    by_contra hn
    have hb := other_bot H Δ μ χ hn
    exact Verma.generator_ne_zero H Δ μ (by
      have hm : Verma.generator H Δ μ ∈ generalizedCentralSpace (M := Verma.Space H Δ μ) χ :=
        ht ▸ Submodule.mem_top
      simpa [hb] using hm)
  · rintro rfl
    exact matching_top H Δ μ

def factorFlag : StandardFiltration (A := (UniversalEnvelopingAlgebra K L)) (Verma.Space H Δ)
    (generalizedCentralSpace (M := Verma.Space H Δ μ) χ) := by
  classical
  by_cases h : χ = (centralCharacter H Δ μ : _ → K)
  · exact StandardFiltration.single μ ((LinearEquiv.ofEq _ _ (h ▸ matching_top H Δ μ)).trans
      Submodule.topEquiv)
  · letI := Submodule.subsingleton_iff_eq_bot.mpr (other_bot H Δ μ χ h)
    exact StandardFiltration.ofSubsingleton

theorem factorFlag_length : (factorFlag H Δ μ χ).length =
    if χ = (centralCharacter H Δ μ : _ → K) then 1 else 0 := by
  classical
  by_cases h : χ = (centralCharacter H Δ μ : _ → K) <;>
    simp [factorFlag, h, StandardFiltration.single, StandardFiltration.ofSubsingleton]

variable {M E : Type*} [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M] [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E] [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]

def extendFlag (hM : IsInCategoryO K L H (nPos H Δ) M) (hE : IsInCategoryO K L H (nPos H Δ) E)
    (F : StandardFiltration (A := (UniversalEnvelopingAlgebra K L)) (Verma.Space H Δ) (generalizedCentralSpace (M := M) χ))
    (f : M →ₗ[(UniversalEnvelopingAlgebra K L)] E) (q : E →ₗ[(UniversalEnvelopingAlgebra K L)] Verma.Space H Δ μ) (hf : Function.Injective f)
    (hq : Function.Surjective q) (he : Function.Exact f q) :
    StandardFiltration (A := (UniversalEnvelopingAlgebra K L)) (Verma.Space H Δ) (generalizedCentralSpace (M := E) χ) :=
  StandardFiltration.ofExact F (factorFlag H Δ μ χ) (CentralProjectionExact.restrictMap f χ)
    (CentralProjectionExact.restrictMap q χ)
    (fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)))
    (CentralProjectionExact.restrict_surjective H Δ hE (Verma.isInCategoryO H Δ μ) q hq χ)
    (CentralProjectionExact.restrict_exact H Δ hM hE f q he χ)

end BGG.CentralProjectionVermaFlags
