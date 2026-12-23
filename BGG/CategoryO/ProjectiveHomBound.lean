import BGG.CategoryO.ProjectiveHeadWeights
import BGG.CategoryO.HomFiniteCategory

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

/-- Evaluation at a fixed lift of the simple highest vector embeds Hom into one weight space. -/
theorem finrank_P_hom_le_weightSpace (μ : H →ₗ[K] K) (N : O H Δ) :
    letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=N.obj)
    letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=N.obj)
    Module.finrank K (P H Δ μ ⟶ N) ≤ Module.finrank K (LieModule.weightSpace N.obj μ) := by
  let C := simpleCover H Δ μ
  letI : IsSimpleModule (UniversalEnvelopingAlgebra K L)
      (NativeVermaExtensions.simpleObj H Δ μ).obj := Verma.simpleQuotient_isSimple H Δ μ
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=C.P.obj)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=C.P.obj)
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=(NativeVermaExtensions.simpleObj H Δ μ).obj)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=(NativeVermaExtensions.simpleObj H Δ μ).obj)
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=N.obj)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=N.obj)
  have hgen : Verma.simpleGenerator H Δ μ ∈ LieModule.weightSpace
      (NativeVermaExtensions.simpleObj H Δ μ).obj μ :=
    (LieModule.mem_weightSpace _ _).mpr (Verma.simpleGenerator_weight H Δ μ)
  obtain ⟨p,hp,hqp⟩ := exists_weight_preimage C.P.property.2.1
    ((envelopingLinearMapToLie C.q.hom.hom).restrictLie H) C.surjective μ hgen
  change C.q.hom.hom p = Verma.simpleGenerator H Δ μ at hqp
  let ev : (P H Δ μ ⟶ N) →ₗ[K] LieModule.weightSpace N.obj μ :=
    { toFun := fun f => ⟨f.hom.hom p, by
        apply (LieModule.mem_weightSpace _ _).mpr
        intro h
        have he := (LieModule.mem_weightSpace _ _).mp hp h
        change UniversalEnvelopingAlgebra.ι K (h:L) • p = μ h • p at he
        change UniversalEnvelopingAlgebra.ι K (h:L) • f.hom.hom p = μ h • f.hom.hom p
        rw [← map_smul,he]
        exact (f.hom.hom.restrictScalars K).map_smul _ _⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hev : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    by_contra hn
    have hk : f.hom.hom.ker ≠ ⊤ := by
      intro ht
      apply hn
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      exact LinearMap.ker_eq_top.mp ht
    have hle := C.proper_le_kernel H Δ f.hom.hom.ker hk
    have hz : f.hom.hom p = 0 := congrArg Subtype.val hf
    have he := hle hz
    change C.q.hom.hom p = 0 at he
    rw [hqp] at he
    exact Verma.simpleGenerator_ne_zero H Δ μ he
  letI := N.property.weightSpace_finite H Δ μ
  exact LinearMap.finrank_le_finrank_of_injective hev
end BGG.ProjectiveClassification
