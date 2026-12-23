import BGG.CategoryO.FiniteWeights
import BGG.CategoryO.Subobjects
import Mathlib.RingTheory.FiniteLength

noncomputable section
namespace BGG

/-- A finite dimensional subspace which meets every strict submodule interval
forces the descending chain condition. -/
theorem isArtinian_of_finite_detector {K A M : Type*} [Field K] [Ring A]
    [Algebra K A] [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] (D : Submodule K M) [Module.Finite K D]
    (hD : ∀ P Q : Submodule A M, P < Q → ∃ v : M, v ∈ Q ∧ v ∈ D ∧ v ∉ P) :
    IsArtinian A M := by
  let f : Submodule A M → Submodule K D :=
    fun P => (P.restrictScalars K).comap D.subtype
  have hf : StrictMono f := by
    intro P Q hPQ
    refine lt_of_le_of_ne (fun v hv => hPQ.le hv) ?_
    obtain ⟨v, hvQ, hvD, hvP⟩ := hD P Q hPQ
    intro he
    have hmem : (⟨v, hvD⟩ : D) ∈ f Q := hvQ
    rw [← he] at hmem
    exact hvP hmem
  exact hf.wellFoundedLT

open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- A finite set containing highest weights for all simple subquotients is
sufficient for finite length. The existence of such a set is a separate theorem. -/
theorem IsInCategoryO.isFiniteLength_of_simple_subquotient_weights
    (hO : IsInCategoryO K L H (nPos H Δ) M) (S : Finset (H →ₗ[K] K))
    (hS : ∀ (Q : Submodule (UniversalEnvelopingAlgebra K L) M)
      (J : Submodule (UniversalEnvelopingAlgebra K L) Q),
      IsSimpleModule (UniversalEnvelopingAlgebra K L) (Q ⧸ J) →
      ∃ μ ∈ S, ∃ v : Q ⧸ J, v ≠ 0 ∧
        HighestWeightQuotient.IsHighestWeight H (nPos H Δ) μ v) :
    IsFiniteLength (UniversalEnvelopingAlgebra K L) M := by
  classical
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  let : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
  let : Module.Finite (UniversalEnvelopingAlgebra K L) M := hO.1
  let D : Submodule K M := ⨆ μ : S, (LieModule.weightSpace M μ.val).toSubmodule
  have hfin (μ : S) : Module.Finite K (LieModule.weightSpace M μ.val) :=
    hO.weightSpace_finite H Δ μ.val
  let : Module.Finite K D := by dsimp [D]; infer_instance
  have hart : IsArtinian (UniversalEnvelopingAlgebra K L) M := by
    apply isArtinian_of_finite_detector D
    intro P Q hPQ
    let T := P.comap Q.subtype
    have hT : T ≠ ⊤ := by
      intro he
      apply hPQ.not_ge
      intro v hv
      have ht : (⟨v, hv⟩ : Q) ∈ T := he ▸ Submodule.mem_top
      exact ht
    obtain ⟨J, hJ, hTJ⟩ := (eq_top_or_exists_le_coatom T).resolve_left hT
    have hsimp : IsSimpleModule (UniversalEnvelopingAlgebra K L) (Q ⧸ J) :=
      isSimpleModule_iff_isCoatom.mpr hJ
    obtain ⟨μ, hμ, v, hv0, hv⟩ := hS Q J hsimp
    let := lieRingModuleOfEnveloping (k := K) (g := L) (M := Q)
    let := lieModuleOfEnveloping (k := K) (g := L) (M := Q)
    let := lieRingModuleOfEnveloping (k := K) (g := L) (M := Q ⧸ J)
    let := lieModuleOfEnveloping (k := K) (g := L) (M := Q ⧸ J)
    have hvweight : v ∈ LieModule.weightSpace (Q ⧸ J) μ := by
      rw [LieModule.mem_weightSpace]
      exact hv.2
    obtain ⟨q, hq, hqv⟩ := exists_weight_preimage (IsInCategoryO.submodule hO Q).2.1
      ((envelopingLinearMapToLie J.mkQ).restrictLie H) J.mkQ_surjective μ hvweight
    have hqweight : (q : M) ∈ LieModule.weightSpace M μ :=
      map_weightSpace_le ((envelopingLinearMapToLie Q.subtype).restrictLie H) μ
        (LieSubmodule.mem_map_of_mem hq)
    refine ⟨q, q.property, ?_, ?_⟩
    · exact (le_iSup (fun μ : S => (LieModule.weightSpace M μ.val).toSubmodule)
        ⟨μ, hμ⟩) hqweight
    · intro hqP
      apply hv0
      have hqJ : q ∈ J := hTJ hqP
      exact hqv.symm.trans ((Submodule.Quotient.mk_eq_zero J).mpr hqJ)
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, hart⟩

end BGG


