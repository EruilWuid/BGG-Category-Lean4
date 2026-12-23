import BGG.CategoryO.TranslationRootCosetWallInvariance

/-! Antidominant Verma multiplicity one in an arbitrary regular integral-root chamber. -/

noncomputable section

namespace BGG.TranslationRootCosetSingleWall

open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open Weight Weight.RationalIntegralSubsystem Weight.RootCosetSubsystemLift Weight.RootCosetPointStabilizer
open TranslationRootCosetUpperClosure Verma.FiniteSimpleRationalNorm
open scoped Classical

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K)

local notation "ρ" => Center.rho H Δ
local notation "ξ" => lam + Center.rho H Δ
local notation "P" => system H (lam + Center.rho H Δ)
local notation "S" => RootPairing.rootSpan (integralRootPairing H (lam + Center.rho H Δ)) ℚ
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

/-- A word in relative simple roots acts by the product of its genuine ambient reflections. -/
def ambientWord (C : (P).Base) (a : List C.support) : G :=
  (a.map (reflection H Δ lam C)).prod

theorem ambientWord_action (C : (P).Base) (a : List C.support) (x : S) :
    (RootWords.word (P) C a • x).val = (ambientWord H Δ lam C a).val • x.val := by
  induction a generalizing x with
  | nil => simp only [ambientWord,List.map_nil,List.prod_nil,RootWords.word_nil,Subgroup.coe_one,one_smul]
  | cons i a ih =>
    rw [RootWords.word_cons,mul_smul,reflection_lift,ih]
    change (reflection H Δ lam C i).val • ((ambientWord H Δ lam C a).val • x.val) =
      ((reflection H Δ lam C i).val*(ambientWord H Δ lam C a).val) • x.val
    exact (mul_smul _ _ _).symm

/-- Every actual ambient integral-group element is a word in any chosen relative simple roots. -/
theorem exists_ambientWord (C : (P).Base) (g : G) :
    ∃ a : List C.support, ambientWord H Δ lam C a = g := by
  obtain ⟨w,hw⟩ := exists_lift H ξ g
  obtain ⟨a,ha,_⟩ := RootWords.exists_minimal_word (P) C w
  refine ⟨a,eq_of_same_subsystem_action H ξ _ g (fun x => ?_)⟩
  exact (ambientWord_action H Δ lam C a x).symm.trans (ha ▸ hw x)

/-- The ordinary antidominant source simple survives every compatible closed-face translation. -/
theorem unit_upperWalls (mu : H →ₗ[K] K)
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0<n →
      ξ ((rootSystem H).coroot a) ≠ (n : K)) :
    upperWalls H Δ lam mu (1 : G) := by
  intro a hp _ n hn
  simpa only [Subgroup.coe_one,Center.dotAction_one] using ha a hp n hn

/-- The antidominant simple has multiplicity one in every Verma on its genuine regular joint orbit. -/
theorem regular_antidominant_multiplicity_one (B : (rationalPairing H).Base) (C : (P).Base)
    (hreg : ∀ j : C.support, ∃ n : ℕ, 0<n ∧
      ξ ((rootSystem H).coroot j.val.val) = (n:K))
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0<n →
      ξ ((rootSystem H).coroot a) ≠ (n : K)) (g : G) :
    characterMultiplicity H Δ
      (Verma.isInCategoryO H Δ (Center.dotAction H Δ g.val lam)) lam = 1 := by
  let m (v : G) := characterMultiplicity H Δ
    (Verma.isInCategoryO H Δ (Center.dotAction H Δ v.val lam)) lam
  have hconst (i : C.support) (v : G) :
      m v = m (v*reflection H Δ lam C i) := by
    obtain ⟨mu,h,hF,hs,hu⟩ := exists_compatible_target H Δ lam C hreg i
    obtain ⟨n,hn,hval⟩ := hreg i
    have hne : ξ ((rootSystem H).coroot i.val.val) ≠ 0 := by
      rw [hval]
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have he := neighbor_multiplicity_eq H Δ lam mu B h C hF i hs hu hne
      (1 : G) (unit_upperWalls H Δ lam mu ha) v
    simpa only [m,Subgroup.coe_one,Center.dotAction_one] using he
  obtain ⟨a,hae⟩ := exists_ambientWord H Δ lam C g
  change m g=1
  rw [← hae]
  clear hae
  induction a using List.reverseRecOn with
  | nil =>
    change characterMultiplicity H Δ
      (Verma.isInCategoryO H Δ (Center.dotAction H Δ 1 lam)) lam = 1
    rw [Center.dotAction_one]
    exact Verma.characterMultiplicity_highest H Δ lam
  | append_singleton a s ih =>
    have he : ambientWord H Δ lam C (a++[s]) =
        ambientWord H Δ lam C a * reflection H Δ lam C s := by
      simp only [ambientWord,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
        List.prod_nil,mul_one]
    rw [he,← hconst s]
    exact ih

end BGG.TranslationRootCosetSingleWall

