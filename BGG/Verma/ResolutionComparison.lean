import BGG.Verma.ResolutionRescaling

/-! Arbitrary nonvanishing anticommuting cover scalars determine a new
differential. Exactness follows by a diagonal comparison preserving degree zero. -/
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
variable (D : Differentials H Δ lam) (hD : ExactAbove H Δ lam D)

local notation "C" => term H Δ lam
local notation "e" => edge H Δ lam hlam

include hlam in
theorem ext_on_covers (E : Differentials H Δ lam)
    (h : ∀ x y, Cover H Δ x y → e D x y = e E x y) : D = E := by
  apply edge_ext H Δ lam hlam
  funext x y
  by_cases hxy : Cover H Δ x y
  · exact h _ _ hxy
  · have hz (d : Differentials H Δ lam) : e d x y = 0 :=
      Classical.byContradiction fun hn => hxy (cover_of_edge_ne H Δ lam hlam d hn)
    rw [hz D,hz E]

include hD in
theorem comparison_of_edges (E : Differentials H Δ lam)
    (hn : ∀ x y, Cover H Δ x y → e E x y ≠ 0) (ha : Anticommutes H Δ (e E)) :
    ∃ (g : W → K) (hg : ∀ x, g x ≠ 0), g w₀ = 1 ∧ E = rescale H Δ lam g hg D := by
  obtain ⟨g,⟨ht,hg,he⟩,_⟩ := existsUnique_gauge H Δ (e E) (e D) hn
    (edge_ne_of_cover H Δ lam hlam D hD) ha (edges_anticommute H Δ lam hlam D hD)
  refine ⟨g,hg,ht,?_⟩
  apply ext_on_covers H Δ lam hlam
  intro x y h
  rw [edge_rescale,eq_div_iff (hg x),mul_comm]
  exact he x y h

include hlam hD in
theorem resolution_comparison (E : Differentials H Δ lam) (hE : ExactAbove H Δ lam E) :
    ∃ σ : ∀ n : ℕ, C n ≅ C n, (σ 0).hom = 𝟙 (C 0) ∧
      ∀ n, (σ (n+1)).hom ≫ E n = D n ≫ (σ n).hom := by
  obtain ⟨g,hg,ht,rfl⟩ := comparison_of_edges H Δ lam hlam D hD E
    (edge_ne_of_cover H Δ lam hlam E hE) (edges_anticommute H Δ lam hlam E hE)
  exact ⟨diagonal H Δ lam g hg,diagonal_zero H Δ lam g hg ht,intertwines H Δ lam g hg D⟩

include hD in
theorem realize_cover_scalars (s : W → W → K)
    (hn : ∀ x y, Cover H Δ x y → s x y ≠ 0) (ha : Anticommutes H Δ s) :
    ∃ E : Differentials H Δ lam, (∀ x y, Cover H Δ x y → e E x y = s x y) ∧
      ExactAbove H Δ lam E ∧
      (∀ {M : Type u} [AddCommGroup M] [Module U M] (a : (C 0).obj →ₗ[U] M),
        Function.Exact (D 0).hom.hom a → Function.Exact (E 0).hom.hom a) ∧
      (∃ σ : ∀ n : ℕ, C n ≅ C n, (σ 0).hom = 𝟙 (C 0) ∧
        ∀ n, (σ (n+1)).hom ≫ E n = D n ≫ (σ n).hom) := by
  obtain ⟨g,⟨ht,hg,he⟩,_⟩ := existsUnique_gauge H Δ s (e D) hn
    (edge_ne_of_cover H Δ lam hlam D hD) ha (edges_anticommute H Δ lam hlam D hD)
  refine ⟨rescale H Δ lam g hg D,?_,exact_rescale H Δ lam g hg D hD,?_,
    diagonal H Δ lam g hg,diagonal_zero H Δ lam g hg ht,intertwines H Δ lam g hg D⟩
  · intro x y h
    rw [edge_rescale,div_eq_iff (hg x),mul_comm (s x y)]
    exact (he x y h).symm
  · intro M _ _ a h
    exact exact_augmentation H Δ lam g hg D ht a h

include hD in
theorem exact_of_anticommuting_edges (E : Differentials H Δ lam)
    (hn : ∀ x y, Cover H Δ x y → e E x y ≠ 0) (ha : Anticommutes H Δ (e E)) :
    ExactAbove H Δ lam E := by
  obtain ⟨g,hg,_,rfl⟩ := comparison_of_edges H Δ lam hlam D hD E hn ha
  exact exact_rescale H Δ lam g hg D hD

end BGG.Verma.ResolutionMaps
