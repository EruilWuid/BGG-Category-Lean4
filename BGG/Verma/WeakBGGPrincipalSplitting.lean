import BGG.Verma.WeakBGGPrincipalResolution
import BGG.CategoryO.SameLengthVermaFlags
import BGG.Weight.LongestWeylRho

noncomputable section
namespace BGG.Verma.WeakBGGPrincipalSplitting
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular WeakBGGPrincipalResolution
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing

def termObj (n : ℕ) : CategoryO.{u,u,u} K L H (nPos H Δ) :=
  ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) (Term H Δ n),
    CategoryODuality.property_of_membership H _ ((WeakBGGTermCategoryO.term_mem H Δ n).submodule _)⟩

theorem exists_orderedSum (n : ℕ) :
    ∃ F : VermaFiltration (M := (termObj H Δ n).obj) H Δ,
      (∀ w : (rootSystem H).weylGroup, F.multiplicity (Center.dotAction H Δ w.val 0) =
        if n = RootWords.length (rootSystem H) Δ w then 1 else 0) ∧
      (∀ i : Fin F.length, ∃ w : (rootSystem H).weylGroup,
        Center.dotAction H Δ w.val 0 = F.label i ∧ RootWords.length (rootSystem H) Δ w = n) ∧
      Nonempty (termObj H Δ n ≅ SameLengthVermaFlags.factorSum H Δ (termObj H Δ n) F F.length le_rfl) := by
  classical
  obtain ⟨F,hF,hs⟩ := exists_principalFlag H Δ n
  have h (i : Fin F.length) := hs (F.label i) (by
    change 0 < Nat.card {j : Fin F.length // F.label j = F.label i}
    rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
    exact ⟨⟨i,rfl⟩⟩)
  refine ⟨F, hF, h, ?_⟩
  choose w hw hl using h
  refine ⟨SameLengthVermaFlags.isoFactorSum H Δ (termObj H Δ n) F 0
    (fun _ => ⟨0, by simp⟩) w (fun i => (hw i).symm) ?_⟩
  intro i j
  rw [Weight.weylLength_eq_card_inversions, Weight.weylLength_eq_card_inversions]
  change (RootWords.inversions (rootSystem H) Δ (w i)).card =
    (RootWords.inversions (rootSystem H) Δ (w j)).card
  rw [← RootWords.length_eq_card_inversions, ← RootWords.length_eq_card_inversions, hl, hl]

end BGG.Verma.WeakBGGPrincipalSplitting
