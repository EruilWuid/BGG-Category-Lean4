import BGG.CategoryO.RegularProjectiveDimension

/-! Extension vanishing against simple factors propagates to their finite-length target. -/
noncomputable section
namespace BGG.ExtCompositionSupport
open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
open StandardFiltrationCriterion
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
attribute [local instance] VermaHigherExtBounds.linkage_noetherian
  VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt
set_option maxHeartbeats 2700000

/-- In a fixed degree the simple-target vanishing hypothesis propagates through a composition series. -/
theorem ext_subsingleton_of_target_support
    (X : CategoryO.{u,u,u} K L H (nPos H Δ)) (n : ℕ)
    {M : Type u} [AddCommGroup M] [Module K M] [Module U M] [IsScalarTower K U M]
    [SMulCommClass U K M] (hM : IsInCategoryO K L H (nPos H Δ) M)
    (h : ∀ ν, 0 < characterMultiplicity H Δ hM ν →
      Subsingleton (Ext X (NativeVermaExtensions.simpleObj H Δ ν) n)) :
    Subsingleton (Ext X (criterionObj H Δ hM) n) := by
  have aux : ∀ {Y : Type u} [AddCommGroup Y] [Module U Y], IsFiniteLength U Y →
      ∀ [Module K Y] [IsScalarTower K U Y] [SMulCommClass U K Y],
      ∀ hY : IsInCategoryO K L H (nPos H Δ) Y,
      (∀ ν, 0 < characterMultiplicity H Δ hY ν →
        Subsingleton (Ext X (NativeVermaExtensions.simpleObj H Δ ν) n)) →
      Subsingleton (Ext X (criterionObj H Δ hY) n) := by
    intro Y _ _ hY
    induction hY with
    | of_subsingleton =>
      intro _ _ _ hY _
      have hz : 𝟙 (criterionObj H Δ hY) = 0 := by
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        ext y
        exact Subsingleton.elim _ _
      apply subsingleton_of_forall_eq 0
      intro e
      rw [← e.comp_mk₀_id, hz, Ext.mk₀_zero, Ext.comp_zero]
    | @of_simple_quotient Y _ _ Q _ _ ih =>
      intro _ _ _ hY hsupport
      have hadd (ν : H →ₗ[K] K) := congrArg (fun c => c ν)
        (characterMultiplicity_submodule_add_quotient H Δ hY Q)
      simp only [Finsupp.add_apply] at hadd
      letI : Subsingleton (Ext X (criterionObj H Δ (hY.submodule Q)) n) :=
        ih (hY.submodule Q) (fun ν hp => hsupport ν (by
          have := characterMultiplicity_nonneg H Δ (hY.quotient Q) ν
          have := hadd ν
          omega))
      obtain ⟨ν,⟨e⟩⟩ := (hY.quotient Q).exists_simpleQuotient_equiv H Δ
      have hmult := (ProjectiveMultiplicity.characterMultiplicity_equiv H Δ (hY.quotient Q)
        (Verma.simpleQuotient_isInCategoryO H Δ ν) e).trans (characterMultiplicity_simple H Δ ν)
      have hp : 0 < characterMultiplicity H Δ hY ν := by
        have hh := hadd ν
        rw [hmult,Finsupp.single_eq_same] at hh
        have := characterMultiplicity_nonneg H Δ (hY.submodule Q) ν
        omega
      letI := hsupport ν hp
      let iso : criterionObj H Δ (hY.quotient Q) ≅ NativeVermaExtensions.simpleObj H Δ ν :=
        ObjectProperty.isoMk _ e.toModuleIso
      letI : Subsingleton (Ext X (criterionObj H Δ (hY.quotient Q)) n) :=
        StandardFiltration.target_ext_subsingleton_of_iso X iso.symm n
      apply subsingleton_of_forall_eq 0
      intro z
      obtain ⟨e',he'⟩ := Ext.covariant_sequence_exact₂ X (submoduleSequence_shortExact H Δ hY Q) z
        (Subsingleton.elim _ _)
      rw [Subsingleton.elim e' 0,Ext.zero_comp] at he'
      exact he'.symm
  exact aux (hM.isFiniteLength H Δ) hM h

/-- A map out of the first term extends to the middle when quotient Ext-one vanishes. -/
theorem exists_hom_extension {C : Type*} [Category C] [Abelian C] [HasExt C]
    {S : ShortComplex C} (hS : S.ShortExact) (Y : C)
    (hExt : Subsingleton (Ext S.X₃ Y 1)) (f : S.X₁ ⟶ Y) :
    ∃ g : S.X₂ ⟶ Y, S.f ≫ g = f := by
  letI := hExt
  obtain ⟨e,he⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ f) (add_zero 1)
    (Subsingleton.elim _ _)
  obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective S.X₂ Y).2 e
  refine ⟨g,(Ext.mk₀_bijective S.X₁ Y).1 ?_⟩
  rw [← Ext.mk₀_comp_mk₀]
  exact he

end BGG.ExtCompositionSupport
