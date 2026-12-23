import BGG.CategoryO.ProjectiveCoverFlags
import BGG.CategoryO.HighestWeightDualityExtensions

noncomputable section
namespace BGG.ProjectiveClassification
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true
attribute [local reducible] NativeVermaExtensions.simpleObj P
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Every nonzero map out of the projective cover detects its head weight in the target. -/
theorem weight_occurs_of_P_map_ne_zero (μ : H →ₗ[K] K)
    (N : O H Δ) (f : P H Δ μ ⟶ N) (hf : f ≠ 0) :
    ∃ v : N.obj, v ≠ 0 ∧ ∀ h : H,
      UniversalEnvelopingAlgebra.ι K (h:L) • v = μ h • v := by
  let C := simpleCover H Δ μ
  letI : IsSimpleModule (UniversalEnvelopingAlgebra K L)
      (NativeVermaExtensions.simpleObj H Δ μ).obj := Verma.simpleQuotient_isSimple H Δ μ
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=C.P.obj)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=C.P.obj)
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=(NativeVermaExtensions.simpleObj H Δ μ).obj)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=(NativeVermaExtensions.simpleObj H Δ μ).obj)
  have hgen : Verma.simpleGenerator H Δ μ ∈ LieModule.weightSpace
      (NativeVermaExtensions.simpleObj H Δ μ).obj μ :=
    (LieModule.mem_weightSpace _ _).mpr (Verma.simpleGenerator_weight H Δ μ)
  obtain ⟨p,hp,hqp⟩ := exists_weight_preimage C.P.property.2.1
    ((envelopingLinearMapToLie C.q.hom.hom).restrictLie H) C.surjective μ hgen
  change C.q.hom.hom p = Verma.simpleGenerator H Δ μ at hqp
  have hk : f.hom.hom.ker ≠ ⊤ := by
    intro ht
    apply hf
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ker_eq_top.mp ht
  have hle := C.proper_le_kernel H Δ f.hom.hom.ker hk
  refine ⟨f.hom.hom p, ?_, ?_⟩
  · intro hz
    have he := hle hz
    change C.q.hom.hom p = 0 at he
    rw [hqp] at he
    exact Verma.simpleGenerator_ne_zero H Δ μ he
  · intro h
    have he := (LieModule.mem_weightSpace _ _).mp hp h
    change UniversalEnvelopingAlgebra.ι K (h:L) • p = μ h • p at he
    rw [← map_smul, he]
    exact (f.hom.hom.restrictScalars K).map_smul _ _
/-- A nonzero map to a dual Verma forces the head weight below its label. -/
theorem le_of_P_to_dualVerma_ne_zero (μ ν : H →ₗ[K] K)
    (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
    (f : P H Δ μ ⟶ HighestWeightDuality.dualVermaObj H Δ τ hτ ν) (hf : f ≠ 0) :
    WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν := by
  obtain ⟨v,hv,hw⟩ := weight_occurs_of_P_map_ne_zero H Δ μ _ f hf
  exact HighestWeightDuality.dualVermaObj_weight_le H Δ τ hτ ν μ v hw hv
/-- Hom vanishes outside the upper set of the projective's head weight. -/
theorem P_to_dualVerma_eq_zero_of_not_le (μ ν : H →ₗ[K] K)
    (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
    (hn : ¬ WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν)
    (f : P H Δ μ ⟶ HighestWeightDuality.dualVermaObj H Δ τ hτ ν) : f = 0 := by
  by_contra hf
  exact hn (le_of_P_to_dualVerma_ne_zero H Δ μ ν τ hτ f hf)
end BGG.ProjectiveClassification





