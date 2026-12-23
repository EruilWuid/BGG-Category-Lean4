import BGG.CategoryO.StandardFiltrationCriterionExt
import BGG.CategoryO.StandardFiltrationHigherExt

/-! Humphreys 6.13: the actual standard-filtration criterion. -/
noncomputable section
namespace BGG.StandardFiltrationCriterion
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
local instance criterion_noetherian :
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
local instance criterion_enoughProjectives :
    EnoughProjectives (CategoryO.{u,u,u} K L H (nPos H Δ)) := CategoryO.enoughProjectives H Δ
local instance criterion_hasExt : HasExt.{u} (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  hasExt_of_enoughProjectives.{u} (CategoryO.{u,u,u} K L H (nPos H Δ))

/-- The Ext-one condition passes to the kernel when the quotient has zero Ext-two. -/
theorem kernel_ext_one_subsingleton
    {S : ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ))} (hS : S.ShortExact)
    (Y : CategoryO.{u,u,u} K L H (nPos H Δ))
    [Subsingleton (Ext S.X₂ Y 1)] [Subsingleton (Ext S.X₃ Y 2)] :
    Subsingleton (Ext S.X₁ Y 1) := by
  apply subsingleton_of_forall_eq 0
  intro e
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ hS Y e (by decide : 1 + 1 = 2)
    (Subsingleton.elim _ _)
  rw [Subsingleton.elim z 0, Ext.comp_zero] at hz
  exact hz.symm

include τ hτ

/-- Ext-one orthogonality to every dual Verma forces an actual finite Verma flag.
The induction runs over all submodules of the original finite-length object, so
it applies to the kernel of any of the constructed Verma epimorphisms. -/
theorem has_vermaFiltration_of_ext_one_vanish
    (X : CategoryO.{u,u,u} K L H (nPos H Δ))
    (hExt : ∀ ν, Subsingleton (Ext X (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) 1)) :
    Nonempty (VermaFiltration (M := X.obj) H Δ) := by
  classical
  letI : IsArtinian (UniversalEnvelopingAlgebra K L) X.obj :=
    ((isFiniteLength_iff_isNoetherian_isArtinian).mp (X.property.isFiniteLength H Δ)).2
  have aux : ∀ Q : Submodule (UniversalEnvelopingAlgebra K L) X.obj,
      (∀ ν, Subsingleton (Ext (criterionObj H Δ (X.property.submodule Q))
        (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) 1)) →
      Nonempty (VermaFiltration (M := Q) H Δ) := by
    intro Q
    induction Q using WellFoundedLT.induction with
    | _ Q ih =>
      intro hQ
      by_cases hzero : Subsingleton Q
      · letI := hzero
        exact ⟨StandardFiltration.ofSubsingleton⟩
      · letI : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hzero
        let A := criterionObj H Δ (X.property.submodule Q)
        obtain ⟨μ, f, hf⟩ := exists_verma_quotient_of_ext_one_vanish H Δ τ hτ A hQ
        let R := f.hom.hom.ker
        let N := criterionObj H Δ (A.property.submodule R)
        let k : N ⟶ A := ObjectProperty.homMk (ModuleCat.ofHom R.subtype)
        let S := ShortComplex.mk k f (by
          apply ObjectProperty.hom_ext
          apply ModuleCat.hom_ext
          ext x
          exact x.property)
        have hS : S.ShortExact := by
          apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
            (categoryOInclusion K L H (nPos H Δ))
          apply ModuleCat.shortComplex_shortExact
          · intro x
            exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
          · exact R.subtype_injective
          · exact hf
        have hN (ν : H →ₗ[K] K) :
            Subsingleton (Ext N (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) 1) := by
          letI : Subsingleton (Ext S.X₂ (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) 1) := hQ ν
          letI : Subsingleton (Ext S.X₃ (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) 2) :=
            StandardFiltration.verma_ext_succ_dualVerma_subsingleton H Δ τ hτ μ ν 1
          exact kernel_ext_one_subsingleton H Δ hS _
        have hR : R ≠ ⊤ := by
          intro he
          obtain ⟨x, hx⟩ := hf (Verma.generator H Δ μ)
          have hm : x ∈ R := he ▸ Submodule.mem_top
          change f.hom.hom x = 0 at hm
          rw [hx] at hm
          exact Verma.generator_ne_zero H Δ μ hm
        let T : Submodule (UniversalEnvelopingAlgebra K L) X.obj := R.map Q.subtype
        have hT : T < Q := by
          have h := (Submodule.map_strictMono_of_injective Q.subtype_injective)
            (lt_top_iff_ne_top.mpr hR)
          simpa only [Submodule.map_top, Submodule.range_subtype] using h
        let e : R ≃ₗ[UniversalEnvelopingAlgebra K L] T :=
          Submodule.equivMapOfInjective Q.subtype Q.subtype_injective R
        let iso : N ≅ criterionObj H Δ (X.property.submodule T) :=
          ObjectProperty.isoMk _ e.toModuleIso
        have hTExt (ν : H →ₗ[K] K) :
            Subsingleton (Ext (criterionObj H Δ (X.property.submodule T))
              (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) 1) := by
          letI := hN ν
          exact StandardFiltration.ext_subsingleton_of_iso iso _ 1
        obtain ⟨G⟩ := ih T hT hTExt
        let F := G.transport e.symm
        have hex : Function.Exact R.subtype f.hom.hom := by
          intro x
          exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
        exact ⟨StandardFiltration.ofExact F
          (StandardFiltration.single μ (LinearEquiv.refl _ _))
          R.subtype f.hom.hom R.subtype_injective hf hex⟩
  let e : criterionObj H Δ (X.property.submodule ⊤) ≅ X :=
    ObjectProperty.isoMk _ (Submodule.topEquiv.toModuleIso)
  have htop (ν : H →ₗ[K] K) :
      Subsingleton (Ext (criterionObj H Δ (X.property.submodule ⊤))
        (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) 1) := by
    letI := hExt ν
    exact StandardFiltration.ext_subsingleton_of_iso e.symm _ 1
  obtain ⟨F⟩ := aux ⊤ htop
  exact ⟨F.transport Submodule.topEquiv⟩

/-- The actual standard-filtration criterion in degree one. -/
theorem has_vermaFiltration_iff_ext_one_vanish
    (X : CategoryO.{u,u,u} K L H (nPos H Δ)) :
    Nonempty (VermaFiltration (M := X.obj) H Δ) ↔
      ∀ ν, Subsingleton (Ext X (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) 1) := by
  constructor
  · rintro ⟨F⟩ ν
    exact StandardFiltration.ext1_dualVerma_subsingleton H Δ X F τ hτ ν
  · exact has_vermaFiltration_of_ext_one_vanish H Δ τ hτ X

/-- All three conditions of Humphreys 6.13 are equivalent, with positive degrees
written as successors: actual flags, all positive Ext vanishing, and Ext-one vanishing. -/
theorem standardFiltration_criterion
    (X : CategoryO.{u,u,u} K L H (nPos H Δ)) :
    (Nonempty (VermaFiltration (M := X.obj) H Δ) ↔
      ∀ (n : ℕ) ν, Subsingleton (Ext X
        (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) (n + 1))) ∧
    ((∀ (n : ℕ) ν, Subsingleton (Ext X
        (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) (n + 1))) ↔
      ∀ ν, Subsingleton (Ext X (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) 1)) := by
  constructor
  · constructor
    · rintro ⟨F⟩ n ν
      exact StandardFiltration.ext_succ_dualVerma_subsingleton H Δ τ hτ n X F ν
    · intro h
      exact has_vermaFiltration_of_ext_one_vanish H Δ τ hτ X (h 0)
  · constructor
    · intro h
      exact h 0
    · intro h
      obtain ⟨F⟩ := has_vermaFiltration_of_ext_one_vanish H Δ τ hτ X h
      intro n ν
      exact StandardFiltration.ext_succ_dualVerma_subsingleton H Δ τ hτ n X F ν
end BGG.StandardFiltrationCriterion
