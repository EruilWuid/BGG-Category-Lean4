import BGG.CategoryO.StandardFiltrationKernel
import BGG.CategoryO.ProjectiveCoverFlagConstraints
import BGG.Verma.Hom
import BGG.Verma.Support

/-! Actual kernels of projective-cover epimorphisms onto Verma modules have
standard filtrations with strictly higher labels. -/
set_option maxHeartbeats 200000
noncomputable section
namespace BGG.ProjectiveClassification
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)

/-- A nonzero Verma homomorphism with equal highest weights is bijective.
This small lemma isolates the equality transport and scalar calculation. -/
theorem verma_hom_bijective_of_weight_eq (ν μ : H →ₗ[K] K)
    (g : Verma.Space H Δ ν →ₗ[UniversalEnvelopingAlgebra K L] Verma.Space H Δ μ)
    (hg : g ≠ 0) (heq : ν = μ) : Function.Bijective g := by
  subst ν
  obtain ⟨c, hc, _⟩ := Verma.endomorphism_eq_scalar H Δ μ g
  have hc0 : c ≠ 0 := by
    intro h
    apply hg
    simpa [h] using hc
  constructor
  · intro x y he
    rw [hc] at he
    change c • x = c • y at he
    have he' := congrArg (fun v : Verma.Space H Δ μ => c⁻¹ • v) he
    simpa [smul_smul, hc0] using he'
  · intro y
    refine ⟨c⁻¹ • y, ?_⟩
    rw [hc]
    simp [LinearMap.smul_apply, smul_smul, hc0]

/-- An upper-labelled actual Verma flag with a unique target label yields a
strictly upper-labelled actual kernel flag for every nonzero map to that Verma.
The ambient module is abstract, so no projective-cover implementation unfolds. -/
theorem verma_kernel_flag_of_upper_labels
    {M : Type u} [AddCommGroup M] [Module (UniversalEnvelopingAlgebra K L) M]
    (μ : H →ₗ[K] K)
    (F : StandardFiltration (A := UniversalEnvelopingAlgebra K L) (Verma.Space H Δ) M)
    (q : M →ₗ[UniversalEnvelopingAlgebra K L] Verma.Space H Δ μ)
    (hq : ∃ x, q x ≠ 0)
    (hupper : ∀ i, WeightLE (k := K)
      (fun a : Δ.support => (rootSystem H).root a) μ (F.label i))
    (hunique : ∃! i : Fin F.length, F.label i = μ) :
    ∃ G : StandardFiltration (A := UniversalEnvelopingAlgebra K L)
        (Verma.Space H Δ) q.ker,
      ∀ j, WeightLE (k := K)
        (fun a : Δ.support => (rootSystem H).root a) μ (G.label j) ∧ G.label j ≠ μ := by
  obtain ⟨i, hz, hn⟩ := F.exists_first_nonzero_layer q hq
  have hgn : F.layerMap q i hz ≠ 0 := F.layerMap_ne_zero q i hz hn
  have hlabel : F.label i = μ :=
    weightLE_antisymm Δ.linearIndepOn_root
      (Verma.highestWeight_le_of_hom_ne_zero H Δ (F.layerMap q i hz) hgn)
      (hupper i)
  have hb : Function.Bijective (F.layerMap q i hz) :=
    verma_hom_bijective_of_weight_eq H Δ (F.label i) μ (F.layerMap q i hz) hgn hlabel
  obtain ⟨hs, hk⟩ := F.layerMap_bijective_conditions q i hz hb
  let G := F.kernelOfLayer q i hz hs hk
  refine ⟨G, ?_⟩
  intro j
  obtain ⟨k, hki, hkj⟩ := F.kernelOfLayer_label q i hz hs hk j
  change G.label j = F.label k at hkj
  rw [hkj]
  refine ⟨hupper k, ?_⟩
  intro he
  obtain ⟨r, hr, hu⟩ := hunique
  exact hki ((hu k he).trans (hu i hlabel).symm)

include τ hτ

/-- Any actual epimorphism from the projective cover to its Verma module has
an actual kernel flag; all its labels lie strictly above the cover's head.
No splitting of this epimorphism is assumed. -/
theorem P_verma_kernel_has_strict_vermaFiltration
    (μ : H →ₗ[K] K)
    (f : P H Δ μ ⟶ CategoryO.vermaObject H Δ μ)
    (hf : Function.Surjective f.hom) :
    ∃ G : VermaFiltration (M := f.hom.hom.ker) H Δ,
      ∀ j, WeightLE (k := K)
        (fun a : Δ.support => (rootSystem H).root a) μ (G.label j) ∧ G.label j ≠ μ := by
  obtain ⟨F⟩ := P_has_vermaFiltration H Δ μ
  have hq : ∃ x, f.hom.hom x ≠ 0 := by
    obtain ⟨x, hx⟩ := hf (Verma.generator H Δ μ)
    exact ⟨x, by rw [hx]; exact Verma.generator_ne_zero H Δ μ⟩
  exact verma_kernel_flag_of_upper_labels H Δ μ F f.hom.hom hq
    (P_flag_label_le H Δ τ hτ μ F)
    (P_flag_existsUnique_self_label H Δ τ hτ μ F)
/-- The kernel-flag existence statement needed for dimension shifting. -/
theorem P_verma_kernel_has_vermaFiltration
    (μ : H →ₗ[K] K)
    (f : P H Δ μ ⟶ CategoryO.vermaObject H Δ μ)
    (hf : Function.Surjective f.hom) :
    Nonempty (VermaFiltration (M := f.hom.hom.ker) H Δ) := by
  obtain ⟨G, _⟩ := P_verma_kernel_has_strict_vermaFiltration H Δ τ hτ μ f hf
  exact ⟨G⟩
/-- The previously constructed cover-to-Verma epimorphism therefore supplies
both an actual epimorphism and a strictly upper-labelled actual kernel flag. -/
theorem P_surjects_verma_with_kernel_flag (μ : H →ₗ[K] K) :
    ∃ f : P H Δ μ ⟶ CategoryO.vermaObject H Δ μ,
      Function.Surjective f.hom ∧
      f ≫ vermaHead H Δ μ = (simpleCover H Δ μ).q ∧
      ∃ G : VermaFiltration (M := f.hom.hom.ker) H Δ,
        ∀ j, WeightLE (k := K)
          (fun a : Δ.support => (rootSystem H).root a) μ (G.label j) ∧ G.label j ≠ μ := by
  obtain ⟨f, hf, hhead⟩ := P_surjects_verma H Δ μ
  exact ⟨f, hf, hhead, P_verma_kernel_has_strict_vermaFiltration H Δ τ hτ μ f hf⟩
end BGG.ProjectiveClassification





