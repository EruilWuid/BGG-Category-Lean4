import BGG.CategoryO.ProjectiveCoverKernelFlags
import BGG.CategoryO.BGGReciprocity
import BGG.CategoryO.ProjectiveEnough
import BGG.CategoryO.HighestWeightExt
import BGG.Verma.BGGNecessity
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! Directed strong linkage is necessary for native Verma-to-Verma Ext-one. -/
noncomputable section
namespace BGG.VermaExtensionLinkage
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local instance linkage_noetherian :
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
local instance linkage_enoughProjectives :
    EnoughProjectives (CategoryO.{u,u,u} K L H (nPos H Δ)) := CategoryO.enoughProjectives H Δ
local instance linkage_hasExt : HasExt.{u} (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  hasExt_of_enoughProjectives.{u} (CategoryO.{u,u,u} K L H (nPos H Δ))

/-- Every label in any actual flag of P(mu) is strongly linked above mu.
This uses positive actual multiplicity, BGG reciprocity and BGG necessity. -/
theorem projective_flag_label_strongLinkage (μ : H →ₗ[K] K)
    (F : VermaFiltration (M := (ProjectiveClassification.P H Δ μ).obj) H Δ)
    (i : Fin F.length) : Verma.StrongLinkage H Δ μ (F.label i) := by
  have hn : Nonempty {j : Fin F.length // F.label j = F.label i} := ⟨⟨i, rfl⟩⟩
  have hp : 0 < F.multiplicity (F.label i) := Nat.card_pos
  apply Verma.strongLinkage_of_characterMultiplicity_pos H Δ (F.label i) μ
  change 0 < characterMultiplicity H Δ
    (NativeVermaExtensions.vermaObj H Δ (F.label i)).property μ
  rw [← Reciprocity.bgg_reciprocity H Δ μ (F.label i) F]
  exact_mod_cast hp

/-- Kernel labels inherit genuine strong linkage by appending the quotient
Verma to obtain another actual flag of the projective cover. -/
theorem projective_kernel_flag_label_strongLinkage (μ : H →ₗ[K] K)
    (f : ProjectiveClassification.P H Δ μ ⟶ CategoryO.vermaObject H Δ μ)
    (hf : Function.Surjective f.hom)
    (G : VermaFiltration (M := f.hom.hom.ker) H Δ)
    (i : Fin G.length) : Verma.StrongLinkage H Δ μ (G.label i) := by
  have hex : Function.Exact f.hom.hom.ker.subtype f.hom.hom := by
    intro x
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
  let F := StandardFiltration.ofExact G
    (StandardFiltration.single μ (LinearEquiv.refl _ _))
    f.hom.hom.ker.subtype f.hom.hom f.hom.hom.ker.subtype_injective hf hex
  let j : Fin F.length := ⟨i.val, by change i.val < G.length + 1; omega⟩
  have hj : F.label j = G.label i := by
    change (if h : i.val < G.length then G.label ⟨i.val, h⟩ else μ) = G.label i
    rw [dif_pos i.isLt]
  have h := projective_flag_label_strongLinkage H Δ μ F j
  rw [hj] at h
  exact h

/-- A nonzero map from an actually flagged module to a Verma detects a factor
mapping nontrivially to that Verma, hence propagates its directed linkage. -/
theorem strongLinkage_of_flag_hom_ne_zero
    {M : Type u} [AddCommGroup M] [Module (UniversalEnvelopingAlgebra K L) M]
    (μ lam : H →ₗ[K] K)
    (F : StandardFiltration (A := UniversalEnvelopingAlgebra K L) (Verma.Space H Δ) M)
    (hF : ∀ i, Verma.StrongLinkage H Δ μ (F.label i))
    (f : M →ₗ[UniversalEnvelopingAlgebra K L] Verma.Space H Δ lam) (hf : f ≠ 0) :
    Verma.StrongLinkage H Δ μ lam := by
  have hx : ∃ x, f x ≠ 0 := by
    by_contra h
    apply hf
    ext x
    exact not_not.mp (fun hx => h ⟨x, hx⟩)
  obtain ⟨i, hz, hn⟩ := F.exists_first_nonzero_layer f hx
  have hg := F.layerMap_ne_zero f i hz hn
  have he : Verma.Embeds H Δ (F.label i) lam :=
    ⟨F.layerMap f i hz, Verma.hom_injective H Δ (F.layerMap f i hz) hg⟩
  exact Verma.strongLinkage_trans H Δ (hF i)
    ((Verma.embeds_iff_strongLinkage H Δ lam (F.label i)).mp he)

/-- No directed strong linkage implies vanishing of the actual native Ext-one.
The Cartan-fixing anti-involution used for kernel flags is the proved Chevalley one. -/
theorem verma_ext_one_subsingleton_of_not_strongLinkage (μ lam : H →ₗ[K] K)
    (hn : ¬ Verma.StrongLinkage H Δ μ lam) :
    Subsingleton (Ext (NativeVermaExtensions.vermaObj H Δ μ)
      (NativeVermaExtensions.vermaObj H Δ lam) 1) := by
  obtain ⟨f, hf, _⟩ := ProjectiveClassification.P_surjects_verma H Δ μ
  obtain ⟨G⟩ := ProjectiveClassification.P_verma_kernel_has_vermaFiltration H Δ
    (Chevalley.rootAntiInvolution H Δ) (Chevalley.rootAntiInvolution_cartan H Δ) μ f hf
  let P := ProjectiveClassification.P H Δ μ
  let N : CategoryO.{u,u,u} K L H (nPos H Δ) :=
    ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) f.hom.hom.ker,
      CategoryODuality.property_of_membership H _ (P.property.submodule f.hom.hom.ker)⟩
  let k : N ⟶ P := ObjectProperty.homMk (ModuleCat.ofHom f.hom.hom.ker.subtype)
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
    · exact Subtype.val_injective
    · exact hf
  letI : Projective S.X₂ := ProjectiveClassification.P_projective H Δ μ
  apply subsingleton_of_forall_eq 0
  intro e
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ hS
    (NativeVermaExtensions.vermaObj H Δ lam) e (Ext.eq_zero_of_projective _)
    (by decide : 1 + 0 = 1)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective N (NativeVermaExtensions.vermaObj H Δ lam)).2 z
  have hg : g = 0 := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    by_contra hgn
    exact hn (strongLinkage_of_flag_hom_ne_zero H Δ μ lam G
      (projective_kernel_flag_label_strongLinkage H Δ μ f hf G) g.hom.hom hgn)
  rw [hg, Ext.mk₀_zero, Ext.comp_zero] at hz
  exact hz.symm

/-- Humphreys 6.5(a): a nonzero native Verma Ext-one class forces strict
strong linkage in the indicated direction. -/
theorem strongLinkage_and_ne_of_verma_ext_one_ne_zero (μ lam : H →ₗ[K] K)
    (e : Ext (NativeVermaExtensions.vermaObj H Δ μ)
      (NativeVermaExtensions.vermaObj H Δ lam) 1) (he : e ≠ 0) :
    Verma.StrongLinkage H Δ μ lam ∧ μ ≠ lam := by
  constructor
  · by_contra hn
    letI := verma_ext_one_subsingleton_of_not_strongLinkage H Δ μ lam hn
    exact he (Subsingleton.elim _ _)
  · intro h
    subst lam
    letI := HighestWeightExt.verma_self_subsingleton H Δ μ
    exact he (Subsingleton.elim _ _)
end BGG.VermaExtensionLinkage
