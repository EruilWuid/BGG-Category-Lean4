import BGG.Verma.WeakBGGTerms
import BGG.Weight.LongestWeylRho

noncomputable section
namespace BGG.Verma.WeakBGGTopTerm
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "m" => RootWords.length (rootSystem H) Δ w₀
local notation "U" => UniversalEnvelopingAlgebra K L

theorem length_eq_finrank : m = finrank K (nNeg H Δ) := by
  classical
  rw [RootWords.length_longest_eq_card]
  have h := Fintype.card_congr (negativeBasisPositiveEquiv H Δ)
  simpa only [Fintype.card_fin, Fintype.card_subtype, RootWords.positiveRoots] using h.symm

theorem topFiber_finrank : finrank K (WeakBGGTerms.Fiber H Δ m) = 1 := by
  change finrank K (⋀[K]^m (BGG.Lie.BorelQuotient.Space H Δ)) = 1
  rw [exteriorPower.finrank_eq, ← (BGG.Lie.BorelQuotient.negativeEquiv H Δ).finrank_eq,
    length_eq_finrank, Nat.choose_self]

set_option maxHeartbeats 1200000 in theorem nonempty_topEquiv : Nonempty (WeakBGGTerms.Term H Δ m ≃ₗ[U]
    Space H Δ (Center.dotAction H Δ (Subtype.val w₀) 0)) := by
  classical
  obtain ⟨F, hlen, _, hmult⟩ := WeakBGGTerms.exists_flag H Δ m
  rw [topFiber_finrank] at hlen
  let μ := Center.dotAction H Δ (Subtype.val w₀) 0
  have hm : F.multiplicity μ = 1 := by
    change F.multiplicity ((Subtype.val w₀).weightEquiv (0 + Center.rho H Δ) - Center.rho H Δ) = 1; rw [zero_add]; exact (hmult w₀).trans (if_pos rfl)
  have hp : 0 < Fintype.card {i : Fin F.length // F.label i = μ} := by
    simpa only [StandardFiltration.multiplicity, Nat.card_eq_fintype_card] using
      (show 0 < F.multiplicity μ by omega)
  obtain ⟨⟨i, hi⟩⟩ := Fintype.card_pos_iff.mp hp
  have iz : i.val = 0 := by have := i.isLt; omega
  have ht : F.step (i.val+1) = ⊤ := F.step_eq_top (by omega)
  have hz : F.step i.val = ⊥ := iz ▸ F.zero
  have hf := F.factor i
  rw [hi, ht, hz] at hf
  exact ⟨Submodule.topEquiv.symm.trans
    ((Submodule.quotEquivOfEqBot _ (Submodule.ker_subtype _)).symm.trans hf)⟩

def topEquiv : WeakBGGTerms.Term H Δ m ≃ₗ[U] Space H Δ (Center.dotAction H Δ (Subtype.val w₀) 0) :=
  (nonempty_topEquiv H Δ).some

end BGG.Verma.WeakBGGTopTerm
