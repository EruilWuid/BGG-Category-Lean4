import BGG.Verma.SignedResolution
import Mathlib.Basic.Real.Basic

/-! Rocha's real normalization in the remark after §6.8. -/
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

def realSign (a : ℝ) := a / |a|

theorem realSign_eq (a : ℝ) (ha : a ≠ 0) : realSign a = 1 ∨ realSign a = -1 := by
  unfold realSign
  rcases lt_or_gt_of_ne ha with h|h
  · right
    rw [abs_of_neg h,div_neg,div_self ha]
  · left
    rw [abs_of_pos h,div_self ha]

theorem realSign_square (a b c d : ℝ) (h : a*b+c*d = 0) :
    realSign a * realSign b + realSign c * realSign d = 0 := by
  unfold realSign
  rw [div_mul_div_comm,div_mul_div_comm,← abs_mul,← abs_mul,
    eq_neg_of_add_eq_zero_left h,abs_neg,neg_div,neg_add_cancel]

local notation "e" => edge H Δ lam hlam

theorem real_normalized_resolution (D : Differentials H Δ lam) (hD : Resolves H Δ lam hlam D)
    (φ : ℝ →+* K) (a : W → W → ℝ)
    (hφ : ∀ x y, Cover H Δ x y → φ (a x y) = e D x y) :
    ∃ E : Differentials H Δ lam, Resolves H Δ lam hlam E ∧
      (∀ x y, Cover H Δ x y → e E x y = φ (realSign (a x y))) ∧
      (∀ x y, Cover H Δ x y → e E x y = 1 ∨ e E x y = -1) ∧
      ∃ σ : ∀ n : ℕ, term H Δ lam n ≅ term H Δ lam n, (σ 0).hom = 𝟙 _ ∧
        ∀ n, (σ (n+1)).hom ≫ E n = D n ≫ (σ n).hom := by
  let s := fun x y => φ (realSign (a x y))
  have hs (x y : W) (h : Cover H Δ x y) : s x y = 1 ∨ s x y = -1 := by
    have hn : a x y ≠ 0 := by
      intro hz
      exact edge_ne_of_cover H Δ lam hlam D hD.1 x y h (by rw [← hφ x y h,hz,map_zero])
    unfold s
    rcases realSign_eq _ hn with he|he <;> rw [he] <;> simp
  have hn (x y : W) (h : Cover H Δ x y) : s x y ≠ 0 := by
    rcases hs _ _ h with he|he <;> rw [he] <;> simp
  have ha : Anticommutes H Δ s := by
    intro x y z u hxy hxz hyu hzu hne
    have h : a x y * a y u + a x z * a z u = 0 := by
      apply φ.injective
      rw [map_add,map_mul,map_mul,map_zero,hφ _ _ hxy,hφ _ _ hyu,hφ _ _ hxz,hφ _ _ hzu]
      exact edges_anticommute H Δ lam hlam D hD.1 x y z u hxy hxz hyu hzu hne
    exact (by simpa only [s,map_add,map_mul,map_zero] using congrArg φ (realSign_square _ _ _ _ h))
  obtain ⟨E,⟨hE,he⟩,_⟩ := existsUnique_prescribed_resolution H Δ lam hlam s hn ha
  refine ⟨E,hE,he,?_,resolution_comparison H Δ lam hlam D hD.1 E hE.1⟩
  intro x y h
  rw [he x y h]
  exact hs x y h

end BGG.Verma.ResolutionMaps
