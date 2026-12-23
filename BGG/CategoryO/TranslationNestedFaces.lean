import BGG.CategoryO.TranslationSurvivingMultiplicity

/-! Transitivity of facet specialization. Different bases may be used for
the two given inclusions of faces, also for nonintegral compatible weights. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationExercises
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationRootCosetProjective
open TranslationReverseVerma TranslationVermaFiltration TranslationCharacters
open TranslationWallRoundTrip Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "χ" => Center.centralCharacter H Δ
local notation "B₀" => RationalRootBaseTransport.base (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "dot" => Center.dotAction H Δ
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

open TranslationRootCosetFaceSign
local notation "R" => rootSystem H

theorem compatible_trans (lam mu nu : Wt)
    (h : Center.IntegralWeight H Δ (mu-lam)) (k : Center.IntegralWeight H Δ (nu-mu)) :
    Center.IntegralWeight H Δ (nu-lam) := by
  rw [show nu-lam = (nu-mu)-(lam-mu) by abel]
  exact Center.integralWeight_sub H Δ k (TranslationAdjunction.reverseCompatible H Δ lam mu h)

theorem specialize_zero (lam mu : Wt) (C : (system H (lam+ρ)).Base)
    (hf : InFace H Δ lam mu C) (a : H.root) (ha : (lam+ρ) ((R).coroot a) = 0) :
    (mu+ρ) ((R).coroot a) = 0 := by
  have hi : IntegralRoot H (lam+ρ) a := ⟨0,by rw [ha,Int.cast_zero]⟩
  let g : rootCosetStabilizer H (lam+ρ) :=
    ⟨RootPairing.Equiv.reflection (R) a,integralReflection_mem_rootCosetStabilizer H _ a hi⟩
  have hg : g.val • (lam+ρ) = lam+ρ := by
    change (R).reflection a (lam+ρ) = _
    rw [RootPairing.reflection_apply]
    change lam+ρ-(lam+ρ) ((R).coroot a) • (R).root a = _
    rw [ha,zero_smul,sub_zero]
  have he := fixes_target_of_source H Δ lam mu C hf g hg
  change (R).reflection a (mu+ρ) = mu+ρ at he
  rw [RootPairing.reflection_apply,sub_eq_self] at he
  exact (smul_eq_zero.mp he).resolve_right ((R).ne_zero a)

theorem specialize_nonnegative (lam mu : Wt) (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C) (a : H.root)
    (ha : ∃ n : ℕ, (lam+ρ) ((R).coroot a) = (n:K)) :
    ∃ n : ℕ, (mu+ρ) ((R).coroot a) = (n:K) := by
  obtain ⟨n,hn⟩ := ha
  cases n with
  | zero =>
    rw [Nat.cast_zero] at hn
    exact ⟨0,by rw [Nat.cast_zero];exact specialize_zero H Δ lam mu C hf a hn⟩
  | succ n =>
    have h1 : (1:rootCosetStabilizer H (lam+ρ)).val = 1 := rfl
    simpa only [h1,Center.dotAction_one] using specialize_positive_coroot H Δ lam mu h C hf 1 a
      (n+1) (Nat.succ_pos n) (by rw [h1,Center.dotAction_one];exact hn)

theorem inFace_trans (lam mu nu : Wt) (k : Center.IntegralWeight H Δ (nu-mu))
    (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C)
    (D : (system H (mu+ρ)).Base) (hg : InFace H Δ mu nu D) :
    InFace H Δ lam nu C := by
  refine ⟨hf.1,?_,?_⟩
  · intro i
    exact specialize_nonnegative H Δ mu nu k D hg i.val.val (hf.2.1 i)
  · intro i hi
    exact specialize_zero H Δ mu nu D hg i.val.val (hf.2.2 i hi)

end BGG.TranslationExercises
