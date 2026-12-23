import BGG.CategoryO.StandardFiltrationExt
import BGG.CategoryO.ProjectiveCoverKernelFlags
import BGG.CategoryO.StandardFiltrationHomMultiplicity
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Higher Ext from Verma-filtered objects to dual Verma modules

The induction is on the Ext degree, with a separate finite-flag induction in
each degree.  Its projective-kernel flags are constructed, not assumed.
-/

noncomputable section
namespace BGG.StandardFiltration
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
universe u v w

section General
variable {C : Type v} [Category.{w} C] [Abelian C] [HasExt C]

/-- Dimension shifting in the vanishing direction for an actual projective presentation. -/
theorem ext_succ_subsingleton_of_projective_kernel {S : ShortComplex C}
    (hS : S.ShortExact) (Y : C) (n : ℕ) [Projective S.X₂]
    [Subsingleton (Ext S.X₁ Y n)] : Subsingleton (Ext S.X₃ Y (n + 1)) := by
  apply subsingleton_of_forall_eq 0
  intro e
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ hS Y e
    (Ext.eq_zero_of_projective _) (Nat.add_comm 1 n)
  rw [Subsingleton.elim z 0, Ext.comp_zero] at hz
  exact hz.symm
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
local instance standardFiltrationHigherExt_noetherian :
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
local instance standardFiltrationHigherExt_enoughProjectives :
    EnoughProjectives (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  CategoryO.enoughProjectives H Δ
local instance standardFiltrationHigherExt_hasExt :
    HasExt.{u} (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  hasExt_of_enoughProjectives.{u} (CategoryO.{u,u,u} K L H (nPos H Δ))

/-- Every positive native Ext from an actual Verma-filtered object to a dual Verma is zero. -/
theorem ext_succ_dualVerma_subsingleton (n : ℕ)
    (M : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M := M.obj) H Δ) (ν : H →ₗ[K] K) :
    Subsingleton (Ext M (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) (n + 1)) := by
  induction n generalizing M with
  | zero => exact ext1_dualVerma_subsingleton H Δ M F τ hτ ν
  | succ n ih =>
    apply ext_subsingleton_of_factors H Δ M _ F (n + 1 + 1)
    intro i
    let μ := F.label i
    obtain ⟨f, hf, _⟩ := ProjectiveClassification.P_surjects_verma H Δ μ
    let P := ProjectiveClassification.P H Δ μ
    let N : CategoryO.{u,u,u} K L H (nPos H Δ) :=
      ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) f.hom.hom.ker,
        CategoryODuality.property_of_membership H _ (P.property.submodule f.hom.hom.ker)⟩
    let k : N ⟶ P := ObjectProperty.homMk (ModuleCat.ofHom f.hom.hom.ker.subtype)
    let S := ShortComplex.mk k f (by
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact x.property)
    have hS : S.ShortExact := by
      apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
        (categoryOInclusion K L H (nPos H Δ))
      apply ModuleCat.shortComplex_shortExact
      · intro x
        exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
      · exact Subtype.val_injective
      · exact hf
    obtain ⟨G⟩ := ProjectiveClassification.P_verma_kernel_has_vermaFiltration H Δ τ hτ μ f hf
    letI := ih N G
    letI : Projective S.X₂ := ProjectiveClassification.P_projective H Δ μ
    exact ext_succ_subsingleton_of_projective_kernel hS _ (n + 1)

/-- Humphreys 6.12 in all positive degrees, on the actual native Ext groups. -/
theorem verma_ext_succ_dualVerma_subsingleton (μ ν : H →ₗ[K] K) (n : ℕ) :
    Subsingleton (Ext (NativeVermaExtensions.vermaObj H Δ μ)
      (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) (n + 1)) := by
  exact ext_succ_dualVerma_subsingleton H Δ τ hτ n _
    (StandardFiltration.single μ (LinearEquiv.refl _ _)) ν

/-- The degree-zero native Ext dimension counts the actual standard factors. -/
theorem finrank_ext_zero_dualVerma_eq_multiplicity
    (M : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M := M.obj) H Δ) (ν : H →ₗ[K] K) :
    Module.finrank K (Ext M (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) 0) =
      F.multiplicity ν := by
  rw [(Ext.linearEquiv₀ (R := K)).finrank_eq]
  exact finrank_hom_dualVerma_eq_multiplicity H Δ τ hτ M F ν
end BGG.StandardFiltration
