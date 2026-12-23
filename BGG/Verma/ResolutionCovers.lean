import BGG.Verma.ResolutionEdges
import BGG.Weight.WeylBruhatSigns

/-! §6.8 for every differential on the prescribed terms exact in positive
degrees. No normalization or nonvanishing is assumed of its entries. -/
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


include hD in
theorem edge_ne_of_cover (x y : W) (h : Cover H Δ x y) : edge H Δ lam hlam D x y ≠ 0 :=
  nonzero_all_covers H Δ (edge H Δ lam hlam D) (row_support H Δ lam hlam D hD)
    (fun a b hab hg _ => square_relation H Δ lam hlam D hD a b hab hg) h.1 h.2

include hD in
theorem edge_ne_iff (x y : W) : edge H Δ lam hlam D x y ≠ 0 ↔ Cover H Δ x y :=
  ⟨cover_of_edge_ne H Δ lam hlam D,edge_ne_of_cover H Δ lam hlam D hD x y⟩

include hlam hD in
theorem nonzero_part_iff {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n) :
    part H Δ lam D w v ≠ 0 ↔ WeylBruhatLE H Δ v.val w.val := by
  change (¬ part H Δ lam D w v = 0) ↔ _
  rw [← not_congr (coefficient_zero_iff H Δ lam hlam D w v)]
  constructor
  · exact coefficient_support H Δ lam hlam D w v
  · intro hvw
    have hl : ℓ w.val = ℓ v.val+1 := by
      simp only [weylLength_eq_rootWords_length,w.property,v.property]
    have hh := reverse_longest_cover H Δ hvw hl
    rw [← edge_at_layer]
    exact edge_ne_of_cover H Δ lam hlam D hD _ _ ⟨.single hh.1,hh.2⟩

include hD in
theorem edges_anticommute : Anticommutes H Δ (edge H Δ lam hlam D) := by
  intro x y z u hxy hxz hyu hzu hne
  have hxu := weylBruhatLE_trans H Δ hxy.1 hyu.1
  have hg : ℓ u = ℓ x+2 := by rw [hyu.2,hxy.2]
  have hc := rank_two_thin H Δ hxu hg
  let : Finite (Mid H Δ x u) := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  let := Fintype.ofFinite (Mid H Δ x u)
  rw [Nat.card_eq_fintype_card] at hc
  let y' : Mid H Δ x u := ⟨y,hxy.1,hyu.1,hxy.2⟩
  let z' : Mid H Δ x u := ⟨z,hxz.1,hzu.1,hxz.2⟩
  have hne' : y' ≠ z' := fun h => hne (congrArg Subtype.val h)
  have hs : ({y',z'} : Finset (Mid H Δ x u)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hne',hc]
  have he := square_relation H Δ lam hlam D hD x u hxu hg
  rw [← hs,Finset.sum_insert (by simp [hne']),Finset.sum_singleton] at he
  exact he

include hD in
theorem unique_vertex_factors (E : Differentials H Δ lam) (hE : ExactAbove H Δ lam E) :
    ∃! g : W → K, g w₀ = 1 ∧ (∀ x, g x ≠ 0) ∧
      ∀ x y, Cover H Δ x y → g x * edge H Δ lam hlam E x y = edge H Δ lam hlam D x y * g y :=
  existsUnique_gauge H Δ (edge H Δ lam hlam E) (edge H Δ lam hlam D)
    (edge_ne_of_cover H Δ lam hlam E hE) (edge_ne_of_cover H Δ lam hlam D hD)
    (edges_anticommute H Δ lam hlam E hE) (edges_anticommute H Δ lam hlam D hD)

theorem exists_bruhat_signs :
    ∃ s : W → W → K, (∀ x y, Cover H Δ x y → s x y = 1 ∨ s x y = -1) ∧
      Anticommutes H Δ s := by
  let h₀ : DominantIntegral H Δ 0 := fun _ => ⟨0,by simp⟩
  let d := differential H Δ 0 h₀
  have hd : ExactAbove H Δ 0 d := WeakBGGMatrixRelations.exact_succ H Δ 0 h₀
  obtain ⟨g,_,_,hc,ha⟩ := exists_sign_rescaling H Δ (edge H Δ 0 h₀ d)
    (edge_ne_of_cover H Δ 0 h₀ d hd) (edges_anticommute H Δ 0 h₀ d hd)
  exact ⟨_,hc,ha⟩

end BGG.Verma.ResolutionMaps
