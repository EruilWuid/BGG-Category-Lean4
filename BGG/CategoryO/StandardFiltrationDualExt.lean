import BGG.CategoryO.StandardFiltrationHigherExt

/-! The exercise following Humphreys 6.12, for two actual standard filtrations. -/
noncomputable section
namespace BGG.StandardFiltration
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
universe u v w

section General
variable {C : Type v} [Category.{w} C] [Abelian C] [HasExt C]

/-- Vanishing in both endpoint targets propagates across a short exact sequence. -/
theorem target_ext_subsingleton_of_ends (X : C) {S : ShortComplex C}
    (hS : S.ShortExact) (n : ℕ)
    [Subsingleton (Ext X S.X₁ n)] [Subsingleton (Ext X S.X₃ n)] :
    Subsingleton (Ext X S.X₂ n) := by
  apply subsingleton_of_forall_eq 0
  intro e
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₂ X hS e (Subsingleton.elim _ _)
  rw [Subsingleton.elim z 0, Ext.zero_comp] at hz
  exact hz.symm

/-- A zero identity also annihilates Ext in its target variable. -/
theorem target_ext_subsingleton_of_id_eq_zero (X Y : C) (n : ℕ) (hY : 𝟙 Y = 0) :
    Subsingleton (Ext X Y n) := by
  apply subsingleton_of_forall_eq 0
  intro e
  have h := Ext.comp_mk₀_id e
  rw [hY, Ext.mk₀_zero, Ext.comp_zero] at h
  exact h.symm

/-- Transport Ext vanishing through an isomorphism of targets. -/
theorem target_ext_subsingleton_of_iso (X : C) {Y Y' : C} (e : Y ≅ Y') (n : ℕ)
    [Subsingleton (Ext X Y n)] : Subsingleton (Ext X Y' n) := by
  apply subsingleton_of_forall_eq 0
  intro z
  have hz : z.comp (Ext.mk₀ e.inv) (add_zero n) = 0 := Subsingleton.elim _ _
  have h := congrArg (fun t : Ext X Y n =>
    t.comp (Ext.mk₀ e.hom) (add_zero n)) hz
  simpa only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    e.inv_hom_id, Ext.comp_mk₀_id, Ext.zero_comp] using h
end General

open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
local instance standardFiltrationDualExt_enoughProjectives :
    EnoughProjectives (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  CategoryO.enoughProjectives H Δ
local instance standardFiltrationDualExt_hasExt :
    HasExt.{u} (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  hasExt_of_enoughProjectives.{u} (CategoryO.{u,u,u} K L H (nPos H Δ))

/-- Every positive Ext from a Verma-filtered object to the dual of a
Verma-filtered object vanishes. Both filtrations are actual module flags. -/
theorem ext_succ_dual_standardFiltration_subsingleton
    (M N : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M := M.obj) H Δ)
    (G : VermaFiltration (M := N.obj) H Δ) (n : ℕ) :
    Subsingleton (Ext M ((CategoryODuality.functor H Δ τ hτ).obj (Opposite.op N)) (n + 1)) := by
  let D := CategoryODuality.functor H Δ τ hτ
  have hs : ∀ j ≤ G.length,
      Subsingleton (Ext M (D.obj (Opposite.op (flagStepObj H Δ N G j))) (n + 1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      let X := flagStepObj H Δ N G 0
      have hX : 𝟙 X = 0 := by
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact G.zero.le x.property
      have hop : 𝟙 (Opposite.op X) = (0 : Opposite.op X ⟶ Opposite.op X) :=
        congrArg Quiver.Hom.op hX
      apply target_ext_subsingleton_of_id_eq_zero
      simpa using congrArg (fun t : Opposite.op X ⟶ Opposite.op X => D.map t) hop
    | succ j ih =>
      intro hj
      let i : Fin G.length := ⟨j, by omega⟩
      let S := flagStepSequence H Δ N G i
      have hT := (flagStepSequence_shortExact H Δ N G i).op.map_of_exact D
      letI : Subsingleton (Ext M (S.op.map D).X₃ (n + 1)) := ih (by omega)
      letI : Subsingleton (Ext M (S.op.map D).X₁ (n + 1)) := by
        change Subsingleton (Ext M (HighestWeightDuality.dualVermaObj H Δ τ hτ
          (G.label i)) (n + 1))
        exact ext_succ_dualVerma_subsingleton H Δ τ hτ n M F (G.label i)
      exact target_ext_subsingleton_of_ends M hT (n + 1)
  letI := hs G.length le_rfl
  let e : flagStepObj H Δ N G G.length ≅ N :=
    ObjectProperty.isoMk _ (LinearEquiv.ofTop (G.step G.length) G.exhaustive).toModuleIso
  exact target_ext_subsingleton_of_iso M (D.mapIso e.symm.op) (n + 1)
end BGG.StandardFiltration
