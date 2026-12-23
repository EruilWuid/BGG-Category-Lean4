import BGG.CategoryO.TranslationRootCosetUpperClosure
import BGG.CategoryO.TranslationNestedFaces

/-! The directed strong-linkage version of the comparison on a facet.
A reflection step can collapse on its boundary, but no step reverses. -/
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
variable (lam mu : H →ₗ[K] K)
local notation "G" => rootCosetStabilizer H (lam+ρ)
local notation "P" => system H (lam+ρ)

theorem specialize_strong (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (P).Base) (hf : InFace H Δ lam mu C)
    {s t : Wt} (hst : Verma.StrongLinkage H Δ s t) :
    ∀ g : G, t = dot g.val lam → ∃ v : G, s = dot v.val lam ∧
        Verma.StrongLinkage H Δ (dot v.val mu) (dot g.val mu) := by
  induction hst with
  | refl =>
    intro g hg
    exact ⟨g,hg,.refl⟩
  | @tail middle top _ hstep ih =>
    intro g hg
    obtain ⟨a,ha,n,hn,hs,hm⟩ := hstep
    rw [hg] at hs hm
    let u := reflectedLabel H Δ lam g a ⟨(n:ℤ),by simpa using hs⟩
    have hu : middle = dot u.val lam := by
      rw [hm,reflectedLabel_dot,hs]
    obtain ⟨v,hv,hvu⟩ := ih u hu
    refine ⟨v,hv,Verma.strongLinkage_trans H Δ hvu ?_⟩
    obtain ⟨k,hk⟩ := specialize_positive_coroot H Δ lam mu h C hf g a n hn hs
    cases k with
    | zero =>
      rw [reflectedLabel_dot,hk,Nat.cast_zero,zero_smul,sub_zero]
      exact .refl
    | succ k =>
      exact .single ⟨a,ha,k+1,Nat.succ_pos k,hk,by rw [reflectedLabel_dot,hk]⟩

theorem linkage_in_closure (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (P).Base) (hf : InFace H Δ lam mu C) (v : W) (g : G)
    (hvg : Verma.StrongLinkage H Δ (dot v.val lam) (dot g.val lam)) :
    Verma.StrongLinkage H Δ (dot v.val mu) (dot g.val mu) := by
  obtain ⟨t,ht,he⟩ := specialize_strong H Δ lam mu h C hf hvg g rfl
  rw [dot_eq_target_of_source H Δ lam mu C hf v (label H Δ lam t) ht]
  exact he

theorem strict_in_same_facet (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (P).Base) (hf : InFace H Δ lam mu C)
    (D : (system H (mu+ρ)).Base) (hr : InFace H Δ mu lam D)
    (v : W) (g : G) (hne : dot v.val lam ≠ dot g.val lam)
    (hvg : Verma.StrongLinkage H Δ (dot v.val lam) (dot g.val lam)) :
    Verma.StrongLinkage H Δ (dot v.val mu) (dot g.val mu) ∧ dot v.val mu ≠ dot g.val mu := by
  exact ⟨linkage_in_closure H Δ lam mu h C hf v g hvg,fun he =>
    hne (dot_eq_target_of_source H Δ mu lam D hr v (label H Δ lam g) he)⟩

end BGG.TranslationExercises
