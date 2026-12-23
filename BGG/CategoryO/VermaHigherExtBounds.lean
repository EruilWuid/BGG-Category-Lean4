import BGG.CategoryO.VermaExtensionBruhat
import BGG.CategoryO.StandardFiltrationHigherExt


/-! Bruhat support and degree bounds for higher native Ext from Verma modules. -/
noncomputable section
namespace BGG.VermaHigherExtBounds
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

/-- Lift a linkage chain starting on a dominant integral orbit to that orbit. -/
theorem dominant_linkage_lift {lam ν : H →ₗ[K] K} (hl : DominantIntegral H Δ lam)
    (w : (rootSystem H).weylGroup)
    (hs : Verma.StrongLinkage H Δ (Center.dotAction H Δ w.val lam) ν) :
    ∃ v : (rootSystem H).weylGroup, Weight.WeylBruhatLE H Δ v w ∧
      ν = Center.dotAction H Δ v.val lam := by
  obtain ⟨v, hv, he⟩ := Weight.strongLinkage_weylDot_lift H Δ
    (Weight.oppositeDotWeight_regularAntidominantIntegral H Δ hl)
    (Weight.oppositeDotWeight_strongLinkage H Δ hs) w
    (Weight.oppositeDotWeight_dotAction H Δ w.val lam)
  refine ⟨v, hv, ?_⟩
  have h := congrArg (Weight.oppositeDotWeight H Δ) he
  simpa only [Weight.oppositeDotWeight_dotAction, Weight.oppositeDotWeight_involution] using h

/-- Dimension shifting through the strictly higher, strongly linked kernel factors. -/
theorem ext_succ_of_strict_factors (μ : H →ₗ[K] K)
    (Y : CategoryO.{u,u,u} K L H (nPos H Δ)) (n : ℕ)
    (h : ∀ ν, Verma.StrongLinkage H Δ μ ν → ν ≠ μ →
      Subsingleton (Ext (NativeVermaExtensions.vermaObj H Δ ν) Y n)) :
    Subsingleton (Ext (NativeVermaExtensions.vermaObj H Δ μ) Y (n+1)) := by
  obtain ⟨f, hf, _⟩ := ProjectiveClassification.P_surjects_verma H Δ μ
  obtain ⟨G, hG⟩ := ProjectiveClassification.P_verma_kernel_has_strict_vermaFiltration H Δ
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
  letI : Subsingleton (Ext N Y n) := StandardFiltration.ext_subsingleton_of_factors H Δ N Y G n
    (fun i => h _ (VermaExtensionLinkage.projective_kernel_flag_label_strongLinkage H Δ μ f hf G i)
      (hG i).2)
  exact StandardFiltration.ext_succ_subsingleton_of_projective_kernel hS Y n

/-- Nonvanishing detects a degree-zero factor at least n Bruhat lengths earlier. -/
theorem exists_hom_support (lam : H →ₗ[K] K) (hl : DominantIntegral H Δ lam)
    (w : (rootSystem H).weylGroup) (Y : CategoryO.{u,u,u} K L H (nPos H Δ)) (n : ℕ)
    (hn : ¬ Subsingleton (Ext
      (NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ w.val lam)) Y n)) :
    ∃ v : (rootSystem H).weylGroup, Weight.WeylBruhatLE H Δ v w ∧
      Weight.weylLength H Δ v + n ≤ Weight.weylLength H Δ w ∧
      ¬ Subsingleton (Ext
        (NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ v.val lam)) Y 0) := by
  classical
  induction n generalizing w with
  | zero => exact ⟨w, .refl, by omega, hn⟩
  | succ n ih =>
    by_contra hall
    apply hn
    apply ext_succ_of_strict_factors H Δ
    intro ν hlink hne
    obtain ⟨v, hv, rfl⟩ := dominant_linkage_lift H Δ hl w hlink
    have hvw : v ≠ w := fun h => hne (congrArg (fun x : (rootSystem H).weylGroup =>
      Center.dotAction H Δ x.val lam) h)
    have hlt := (Weight.weylBruhatLE_eq_or_length_lt H Δ hv).resolve_left hvw
    by_contra hnon
    obtain ⟨z, hz, hlen, hzero⟩ := ih v hnon
    exact hall ⟨z, Weight.weylBruhatLE_trans H Δ hz hv, by omega, hzero⟩

/-- The arbitrary-target Ext form of the upper bound on Verma projective dimension. -/
theorem ext_subsingleton_above_length (lam : H →ₗ[K] K) (hl : DominantIntegral H Δ lam)
    (w : (rootSystem H).weylGroup) (Y : CategoryO.{u,u,u} K L H (nPos H Δ)) (n : ℕ)
    (hn : Weight.weylLength H Δ w < n) :
    Subsingleton (Ext (NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ w.val lam)) Y n) := by
  by_contra h
  obtain ⟨v, _, hlen, _⟩ := exists_hom_support H Δ lam hl w Y n h
  omega

/-- The Verma-to-Verma nonvanishing range in the actual Bruhat order and length. -/
theorem verma_ext_support (lam : H →ₗ[K] K) (hl : DominantIntegral H Δ lam)
    (x w : (rootSystem H).weylGroup) (n : ℕ)
    (hn : ¬ Subsingleton (Ext
      (NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ w.val lam))
      (NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ x.val lam)) n)) :
    Weight.WeylBruhatLE H Δ x w ∧
      Weight.weylLength H Δ x + n ≤ Weight.weylLength H Δ w := by
  classical
  obtain ⟨v, hv, hlen, hzero⟩ := exists_hom_support H Δ lam hl w _ n hn
  let X := NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ v.val lam)
  let Y := NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ x.val lam)
  have hex : ∃ g : X ⟶ Y, g.hom.hom ≠ 0 := by
    by_contra! h
    apply hzero
    apply subsingleton_of_forall_eq 0
    intro e
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective X Y).2 e
    have hg : g = 0 := by
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      exact h g
    rw [hg, Ext.mk₀_zero]
  obtain ⟨g, hg⟩ := hex
  have he : Verma.Embeds H Δ (Center.dotAction H Δ v.val lam) (Center.dotAction H Δ x.val lam) :=
    ⟨g.hom.hom, Verma.hom_injective H Δ _ hg⟩
  have hx := (Weight.dominant_strongLinkage_iff_weylBruhatLE H Δ hl v x).mp
    ((Verma.embeds_iff_strongLinkage H Δ _ _).mp he)
  refine ⟨Weight.weylBruhatLE_trans H Δ hx hv, ?_⟩
  rcases Weight.weylBruhatLE_eq_or_length_lt H Δ hx with rfl | hlt <;> omega
end BGG.VermaHigherExtBounds
