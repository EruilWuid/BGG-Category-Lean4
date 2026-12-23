import BGG.CategoryO.StandardFiltrationHomSteps

/-!
# Ext vanishing along actual Verma filtrations

The first result works in every degree, provided the individual factors vanish.
The final theorem supplies that premise in degree one from the proved
Verma--dual-Verma splitting theorem; it does not assert higher vanishing.
-/

noncomputable section
namespace BGG.StandardFiltration
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
universe u v w

section General
variable {C : Type v} [Category.{w} C] [Abelian C] [HasExt C]

/-- Vanishing at both ends of a short exact sequence implies vanishing in the middle. -/
theorem ext_subsingleton_of_ends {S : ShortComplex C} (hS : S.ShortExact)
    (Y : C) (n : ℕ) [Subsingleton (Ext S.X₁ Y n)] [Subsingleton (Ext S.X₃ Y n)] :
    Subsingleton (Ext S.X₂ Y n) := by
  apply subsingleton_of_forall_eq 0
  intro e
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₂ hS Y e (Subsingleton.elim _ _)
  rw [Subsingleton.elim z 0, Ext.comp_zero] at hz
  exact hz.symm

/-- A zero identity makes every Ext group with that source vanish. -/
theorem ext_subsingleton_of_id_eq_zero (X Y : C) (n : ℕ) (hX : 𝟙 X = 0) :
    Subsingleton (Ext X Y n) := by
  apply subsingleton_of_forall_eq 0
  intro e
  have h := Ext.mk₀_id_comp e
  rw [hX, Ext.mk₀_zero, Ext.zero_comp] at h
  exact h.symm

/-- Transport vanishing across an actual isomorphism of the source object. -/
theorem ext_subsingleton_of_iso {X X' : C} (e : X ≅ X') (Y : C) (n : ℕ)
    [Subsingleton (Ext X Y n)] : Subsingleton (Ext X' Y n) := by
  apply subsingleton_of_forall_eq 0
  intro z
  have hz : (Ext.mk₀ e.hom).comp z (zero_add n) = 0 := Subsingleton.elim _ _
  have h := congrArg (fun t : Ext X Y n =>
    (Ext.mk₀ e.inv).comp t (zero_add n)) hz
  simpa only [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    e.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] using h
end General

open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

section Filtration
variable [HasExt.{u} (CategoryO.{u,u,u} K L H (nPos H Δ))]

/-- Factorwise vanishing propagates to every actual submodule in a finite Verma flag. -/
theorem flagStep_ext_subsingleton (M Y : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M := M.obj) H Δ) (n : ℕ)
    (hfactors : ∀ i : Fin F.length,
      Subsingleton (Ext (NativeVermaExtensions.vermaObj H Δ (F.label i)) Y n))
    (j : ℕ) (hj : j ≤ F.length) :
    Subsingleton (Ext (flagStepObj H Δ M F j) Y n) := by
  induction j with
  | zero =>
    apply ext_subsingleton_of_id_eq_zero
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact F.zero.le x.property
  | succ j ih =>
    let i : Fin F.length := ⟨j, by omega⟩
    letI := ih (by omega)
    letI := hfactors i
    exact ext_subsingleton_of_ends (flagStepSequence_shortExact H Δ M F i) Y n

/-- Ext vanishes on a Verma-filtered object whenever it vanishes on its actual factors. -/
theorem ext_subsingleton_of_factors (M Y : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M := M.obj) H Δ) (n : ℕ)
    (hfactors : ∀ i : Fin F.length,
      Subsingleton (Ext (NativeVermaExtensions.vermaObj H Δ (F.label i)) Y n)) :
    Subsingleton (Ext M Y n) := by
  letI := flagStep_ext_subsingleton H Δ M Y F n hfactors F.length le_rfl
  let e : flagStepObj H Δ M F F.length ≅ M :=
    ObjectProperty.isoMk _ (LinearEquiv.ofTop (F.step F.length) F.exhaustive).toModuleIso
  exact ext_subsingleton_of_iso e Y n
end Filtration

section DegreeOne
variable [IsAlgClosed K]
local instance standardFiltrationExt_enoughProjectives :
    EnoughProjectives (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  CategoryO.enoughProjectives H Δ
local instance standardFiltrationExt_hasExt :
    HasExt.{u} (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  hasExt_of_enoughProjectives.{u} (CategoryO.{u,u,u} K L H (nPos H Δ))

/-- The forward implication in degree one of the standard-filtration Ext criterion. -/
theorem ext1_dualVerma_subsingleton (M : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M := M.obj) H Δ)
    (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
    (ν : H →ₗ[K] K) :
    Subsingleton (Ext M (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) 1) := by
  apply ext_subsingleton_of_factors H Δ M _ F 1
  intro i
  exact HighestWeightExt.verma_dualVerma_subsingleton H Δ τ hτ (F.label i) ν

/-- A Verma-filtered quotient removes the obstruction to extending a map into a dual Verma. -/
theorem hom_restriction_surjective_of_vermaFiltration
    {S : ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ))} (hS : S.ShortExact)
    (F : VermaFiltration (M := S.X₃.obj) H Δ)
    (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
    (ν : H →ₗ[K] K) :
    Function.Surjective
      (Linear.leftComp K (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) S.f) := by
  letI := ext1_dualVerma_subsingleton H Δ S.X₃ F τ hτ ν
  exact hom_restriction_surjective hS _
end DegreeOne
end BGG.StandardFiltration
