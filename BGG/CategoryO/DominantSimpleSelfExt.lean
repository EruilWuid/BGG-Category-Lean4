import BGG.CategoryO.BGGSelfExtShift

/-! The Betti numbers of the dominant integral simple in category O.
In particular the top self-extension space mentioned in §6.9 has dimension one. -/
set_option Elab.async false
noncomputable section
namespace BGG.BGGGlobalDimension
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits LieAlgebra.IsKilling Module
open Verma Verma.BGGSyzygies Verma.WeakBGGRegularSplitting Verma.WeakBGGCanonicalBiproduct
open scoped ModuleCat.Algebra Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
attribute [local instance] VermaHigherExtBounds.linkage_enoughProjectives
  VermaHigherExtBounds.linkage_hasExt HasFiniteBiproducts.of_hasFiniteProducts
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "m" => RootWords.length (rootSystem H) Δ w₀
local notation "Y" => NativeVermaExtensions.simpleObj H Δ lam
local notation "T" => termObj H Δ lam hlam
local notation "Z" => cycleObj H Δ lam hlam
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false


include hlam in
theorem even_self_ext_rank (r : ℕ) :
    finrank K (Ext Y Y (2*r)) = Nat.card (Layer H Δ r) := by
  have h := cycle_ext_even H Δ lam hlam 0 r
  rw [zero_add,zero_add] at h
  exact h

include hlam in
theorem odd_self_ext_vanish (r : ℕ) : Subsingleton (Ext Y Y (2*r+1)) := by
  have h := cycle_ext_odd H Δ lam hlam 0 r
  rw [zero_add] at h
  exact h

omit [IsAlgClosed K] in
theorem longest_layer_card : Nat.card (Layer H Δ m) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨w₀,rfl⟩,?_⟩
  intro w
  apply Subtype.ext
  apply (RootWords.existsUnique_longest (rootSystem H) Δ).unique _ (RootWords.length_longest _ Δ)
  intro v
  rw [w.property]
  exact RootWords.length_longest _ Δ v

include hlam in
theorem top_self_ext_rank : finrank K (Ext Y Y (2*m)) = 1 := by
  rw [even_self_ext_rank H Δ lam hlam,longest_layer_card]

include hlam in
theorem self_ext_all_degrees (n : ℕ) :
    finrank K (Ext Y Y n) = if n % 2 = 0 then Nat.card (Layer H Δ (n/2)) else 0 := by
  by_cases h : n % 2 = 0
  · rw [ite_eq_left h]
    exact (congrArg (fun k => finrank K (Ext Y Y k))
      (show n = 2*(n/2) by omega)).trans (even_self_ext_rank H Δ lam hlam _)
  · rw [ite_eq_right h]
    have he : n = 2*(n/2)+1 := by omega
    let : Subsingleton (Ext Y Y n) := he.symm ▸ odd_self_ext_vanish H Δ lam hlam (n/2)
    exact finrank_zero_of_subsingleton

end BGG.BGGGlobalDimension
