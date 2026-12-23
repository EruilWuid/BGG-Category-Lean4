import BGG.Weight.WeylBaseComparison
import BGG.Verma.ExtremalWeights
import BGG.Center.SimpleCharacter
import BGG.CategoryO.FiniteRepresentation

/-! Finite simple modules and central characters under a change of positive system. -/
noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight BGG.RootWords
open scoped Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ Γ : (rootSystem H).Base)
local notation "Φ" => rootSystem H
local notation "σ" => RootPairing.weylGroupToPerm (rootSystem H)
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "Wt" => H →ₗ[K] K
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "UH" => UniversalEnvelopingAlgebra K H
local notation "Z" => Subalgebra.center K (UniversalEnvelopingAlgebra K L)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open BGG.Verma BGG.Weight.WeylBaseComparison
attribute [local instance] Verma.simpleLieRingModule Verma.simpleLieModule
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Dot action is affine with linear part the ordinary Weyl action. -/
theorem dotAction_add_weight (w : W) (μ ν : Wt) :
    dotAction H Δ w.val (μ+ν) = dotAction H Δ w.val μ + w • ν := by
  change w • (μ + ν + rho H Δ) - rho H Δ = w • (μ + rho H Δ) - rho H Δ + w • ν
  simp only [smul_add]
  abel

theorem dotAction_sub_dotAction (w : W) (μ ν : Wt) :
    dotAction H Δ w.val μ - dotAction H Δ w.val ν = w • (μ-ν) := by
  have h := dotAction_add_weight H Δ w ν (μ-ν)
  rw [show ν + (μ-ν) = μ by abel] at h
  rw [h,add_sub_cancel_left]

/-- A matching Weyl element identifies the two highest weights of the same
finite simple representation for different choices of positive roots. -/
theorem simpleQuotient_equiv_change_base (w : W) (hw : Matches H Δ Γ w)
    (lam : Wt) (hl : DominantIntegral H Δ lam) :
    Nonempty (SimpleQuotient H Δ lam ≃ₗ[U] SimpleQuotient H Γ (w • lam)) := by
  let := simpleQuotient_finite_of_dominantIntegral H Δ lam hl
  let := simpleQuotient_isSimple H Δ lam
  obtain ⟨ν,⟨e⟩⟩ := (isInCategoryO_of_finite H (nPos H Γ)
    (M := SimpleQuotient H Δ lam)).exists_simpleQuotient_equiv H Γ
  have hc (χ : Wt) : weightCharacter (M := SimpleQuotient H Δ lam) χ =
      weightCharacter (M := SimpleQuotient H Γ ν) χ :=
    Int.ofNat_inj.mp (congrFun (formalCharacter_eq_of_equiv (H := H) e) χ)
  have h₁ : WeightLE (k := K) (fun i : Γ.support => (Φ).root i) (w • lam) ν := by
    by_contra hn
    have hz := simple_character_eq_zero_of_not_le H Γ ν _ hn
    rw [← hc,simple_character_extremal H Δ lam hl] at hz
    exact one_ne_zero hz
  have h₂ : WeightLE (k := K) (fun i : Δ.support => (Φ).root i) (w⁻¹ • ν) lam := by
    by_contra hn
    have hz := simple_character_eq_zero_of_not_le H Δ lam _ hn
    rw [WeightReflection.weightCharacter_weyl,hc,simple_character_highest] at hz
    exact one_ne_zero hz
  have h₃ := matches_order H Δ Γ hw h₁
  rw [inv_smul_smul] at h₃
  have hν : ν = w • lam := by
    rw [weightLE_antisymm Δ.linearIndepOn_root h₃ h₂,smul_inv_smul]
  subst ν
  exact ⟨e⟩

/-- A finite simple module has the same central character in the two descriptions. -/
theorem centralCharacter_change_base (w : W) (hw : Matches H Δ Γ w)
    (lam : Wt) (hl : DominantIntegral H Δ lam) :
    centralCharacter H Δ lam = centralCharacter H Γ (w • lam) := by
  obtain ⟨e⟩ := simpleQuotient_equiv_change_base H Δ Γ w hw lam hl
  apply AlgHom.ext
  intro z
  apply smul_left_injective K (simpleGenerator_ne_zero H Δ lam)
  exact (central_smul_simpleQuotient H Δ lam z _).symm.trans
    (central_smul_of_simpleQuotient_equiv H Γ _ e z _)

/-- At any dominant integral test weight, the two central-character functions
agree after the appropriate shifts by rho. -/
theorem shifted_character_change_base (lam : Wt) (hl : DominantIntegral H Δ lam) :
    centralCharacter H Δ lam = centralCharacter H Γ (lam + rho H Δ - rho H Γ) := by
  obtain ⟨w,hw⟩ := exists_matches H Δ Γ
  rw [centralCharacter_change_base H Δ Γ w hw lam hl]
  apply AlgHom.ext
  intro z
  have he : dotAction H Γ w.val (lam + rho H Δ - rho H Γ) = w • lam := by
    change w • (lam + rho H Δ - rho H Γ + rho H Γ) - rho H Γ = _
    rw [sub_add_cancel,smul_add,matches_rho H Δ Γ hw,add_sub_cancel_right]
  exact he ▸ centralCharacter_weyl_dotAction H Γ w (lam + rho H Δ - rho H Γ) z

end BGG.Center
