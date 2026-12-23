import BGG.CategoryO.ExtCompositionSupport

/-! Vanishing from all actual simple factors propagates to a finite-length source. -/

noncomputable section

namespace BGG.ExtSourceCompositionSupport

open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
open StandardFiltrationCriterion
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] VermaHigherExtBounds.linkage_noetherian
  VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt

universe u

section General

variable {C : Type*} [Category C] [Abelian C] [HasExt C]

/-- Ext vanishing is invariant under isomorphism of the source. -/
theorem source_subsingleton_of_iso {A B : C} (e : A ≅ B) (Y : C) (n : ℕ)
    (hB : Subsingleton (Ext B Y n)) : Subsingleton (Ext A Y n) := by
  letI := hB
  apply subsingleton_of_forall_eq 0
  intro z
  have hz : (Ext.mk₀ e.inv).comp z (zero_add n) = 0 := Subsingleton.elim _ _
  calc
    z = (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp z (zero_add n)) (zero_add n) := by
      rw [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp]
    _ = 0 := by rw [hz, Ext.comp_zero]

/-- If the middle term has zero Ext in degree `n`, a nonzero class from the first term forces
a nonzero class from the quotient in the next degree. -/
theorem ext_succ_not_subsingleton {S : ShortComplex C} (hS : S.ShortExact) (Y : C) (n : ℕ)
    (hB : Subsingleton (Ext S.X₂ Y n)) (hA : ¬ Subsingleton (Ext S.X₁ Y n)) :
    ¬ Subsingleton (Ext S.X₃ Y (n+1)) := by
  intro hQ
  letI := hB
  letI := hQ
  apply hA
  apply subsingleton_of_forall_eq 0
  intro z
  obtain ⟨x,hx⟩ := Ext.contravariant_sequence_exact₁ hS Y z (show 1+n = n+1 by omega)
    (Subsingleton.elim _ _)
  rw [Subsingleton.elim x 0, Ext.comp_zero] at hx
  exact hx.symm

end General

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
set_option maxHeartbeats 2700000

/-- The vanishing from each simple constituent implies vanishing from its actual finite-length source. -/
theorem ext_subsingleton_of_source_support (Y : CategoryO.{u,u,u} K L H (nPos H Δ)) (n : ℕ)
    {M : Type u} [AddCommGroup M] [Module K M] [Module U M] [IsScalarTower K U M]
    [SMulCommClass U K M] (hM : IsInCategoryO K L H (nPos H Δ) M)
    (h : ∀ ν, 0 < characterMultiplicity H Δ hM ν →
      Subsingleton (Ext (NativeVermaExtensions.simpleObj H Δ ν) Y n)) :
    Subsingleton (Ext (criterionObj H Δ hM) Y n) := by
  have aux : ∀ {X : Type u} [AddCommGroup X] [Module U X], IsFiniteLength U X →
      ∀ [Module K X] [IsScalarTower K U X] [SMulCommClass U K X],
      ∀ hX : IsInCategoryO K L H (nPos H Δ) X,
      (∀ ν, 0 < characterMultiplicity H Δ hX ν →
        Subsingleton (Ext (NativeVermaExtensions.simpleObj H Δ ν) Y n)) →
      Subsingleton (Ext (criterionObj H Δ hX) Y n) := by
    intro X _ _ hX
    induction hX with
    | of_subsingleton =>
      intro _ _ _ hX _
      have hz : 𝟙 (criterionObj H Δ hX) = 0 := by
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        ext x
        exact Subsingleton.elim _ _
      apply subsingleton_of_forall_eq 0
      intro e
      rw [← Ext.mk₀_id_comp e, hz, Ext.mk₀_zero, Ext.zero_comp]
    | @of_simple_quotient X _ _ Q _ _ ih =>
      intro _ _ _ hX hsupport
      have hadd (ν : H →ₗ[K] K) := congrArg (fun c => c ν)
        (characterMultiplicity_submodule_add_quotient H Δ hX Q)
      simp only [Finsupp.add_apply] at hadd
      letI : Subsingleton (Ext (criterionObj H Δ (hX.submodule Q)) Y n) :=
        ih (hX.submodule Q) (fun ν hp => hsupport ν (by
          have := characterMultiplicity_nonneg H Δ (hX.quotient Q) ν
          have := hadd ν
          omega))
      obtain ⟨ν,⟨e⟩⟩ := (hX.quotient Q).exists_simpleQuotient_equiv H Δ
      have hmult := (ProjectiveMultiplicity.characterMultiplicity_equiv H Δ (hX.quotient Q)
        (Verma.simpleQuotient_isInCategoryO H Δ ν) e).trans (characterMultiplicity_simple H Δ ν)
      have hp : 0 < characterMultiplicity H Δ hX ν := by
        have hh := hadd ν
        rw [hmult, Finsupp.single_eq_same] at hh
        have := characterMultiplicity_nonneg H Δ (hX.submodule Q) ν
        omega
      let iso : criterionObj H Δ (hX.quotient Q) ≅ NativeVermaExtensions.simpleObj H Δ ν :=
        ObjectProperty.isoMk _ e.toModuleIso
      letI : Subsingleton (Ext (criterionObj H Δ (hX.quotient Q)) Y n) :=
        source_subsingleton_of_iso iso Y n (hsupport ν hp)
      apply subsingleton_of_forall_eq 0
      intro z
      obtain ⟨e',he'⟩ := Ext.contravariant_sequence_exact₂ (submoduleSequence_shortExact H Δ hX Q) Y z
        (Subsingleton.elim _ _)
      rw [Subsingleton.elim e' 0, Ext.comp_zero] at he'
      exact he'.symm
  exact aux (hM.isFiniteLength H Δ) hM h

end BGG.ExtSourceCompositionSupport
