import BGG.Verma.ResolutionComparison
import BGG.Verma.BottNegativeResolution

/-! Realization and uniqueness on the prescribed Verma sums, including
the actual surjective augmentation to L(λ). -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma.ResolutionMaps
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open WeakBGGCanonicalBiproduct WeakBGGScalarMatrix BGG.Weight
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "len" => RootWords.length (rootSystem H) Δ
local notation "ℓ" => weylLength H Δ
local notation "w₀" => RootWords.longest (rootSystem H) Δ
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

open BGG.Weight.WeylBruhatGauge
local notation "C" => term H Δ lam
local notation "e" => edge H Δ lam hlam

def augmentation (hlam : DominantIntegral H Δ lam) : (C 0).obj →ₗ[U] SimpleQuotient H Δ lam :=
  (WeakBGGRegularResolution.augmentation H Δ lam).comp
    (BottNegativeResolution.splitUnderlying H Δ lam hlam 0).symm.toLinearMap

def Resolves (D : Differentials H Δ lam) : Prop :=
  ExactAbove H Δ lam D ∧ Function.Exact (D 0).hom.hom (augmentation H Δ lam hlam) ∧
    Function.Surjective (augmentation H Δ lam hlam)

theorem canonical_resolves :
    Resolves H Δ lam hlam (differential H Δ lam hlam) := by
  refine ⟨WeakBGGMatrixRelations.exact_succ H Δ lam hlam,?_,?_⟩
  · intro x
    exact BottNegativeResolution.exact_zero H Δ lam hlam x
  · intro y
    exact BottNegativeResolution.augmentation_surjective H Δ lam hlam y

theorem existsUnique_prescribed_resolution (s : W → W → K)
    (hs : ∀ x y, Cover H Δ x y → s x y ≠ 0) (ha : Anticommutes H Δ s) :
    ∃! D : Differentials H Δ lam,
      Resolves H Δ lam hlam D ∧ ∀ x y, Cover H Δ x y → e D x y = s x y := by
  obtain ⟨hd,h0,hsur⟩ := canonical_resolves H Δ lam hlam
  obtain ⟨D,he,hD,hD₀,_⟩ :=
    realize_cover_scalars H Δ lam hlam (differential H Δ lam hlam) hd s hs ha
  refine ⟨D,⟨⟨hD,hD₀ _ h0,hsur⟩,he⟩,?_⟩
  intro E hE
  apply ext_on_covers H Δ lam hlam
  exact fun x y hxy => (hE.2 x y hxy).trans (he x y hxy).symm

theorem resolves_iff_cover_conditions (D : Differentials H Δ lam) :
    Resolves H Δ lam hlam D ↔
      (∀ x y, Cover H Δ x y → e D x y ≠ 0) ∧ Anticommutes H Δ (e D) := by
  constructor
  · exact fun h => ⟨edge_ne_of_cover H Δ lam hlam D h.1,edges_anticommute H Δ lam hlam D h.1⟩
  · rintro ⟨hn,ha⟩
    obtain ⟨E,⟨hE,he⟩,_⟩ := existsUnique_prescribed_resolution H Δ lam hlam (e D) hn ha
    exact ext_on_covers H Δ lam hlam E D he ▸ hE

theorem signed_bgg_resolution :
    ∃ D : Differentials H Δ lam, Resolves H Δ lam hlam D ∧
      (∀ x y, Cover H Δ x y → e D x y = 1 ∨ e D x y = -1) ∧
      Anticommutes H Δ (e D) ∧
      ∃ σ : ∀ n : ℕ, C n ≅ C n, (σ 0).hom = 𝟙 (C 0) ∧
        ∀ n, (σ (n+1)).hom ≫ D n = differential H Δ lam hlam n ≫ (σ n).hom := by
  obtain ⟨s,hs,ha⟩ := exists_bruhat_signs H Δ
  have hn (x y : W) (h : Cover H Δ x y) : s x y ≠ 0 := by
    rcases hs x y h with he|he <;> rw [he] <;> simp
  obtain ⟨D,⟨hD,he⟩,_⟩ := existsUnique_prescribed_resolution H Δ lam hlam s hn ha
  refine ⟨D,hD,?_,edges_anticommute H Δ lam hlam D hD.1,?_⟩
  · intro x y h
    rw [he x y h]
    exact hs x y h
  · exact resolution_comparison H Δ lam hlam _ (canonical_resolves H Δ lam hlam).1 D hD.1

end BGG.Verma.ResolutionMaps
