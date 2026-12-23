import BGG.CategoryO.TranslationNaturalTransitivity
import BGG.CategoryO.TranslationSharedWall
import BGG.CategoryO.TranslationShuffling
import Mathlib.CategoryTheory.Adjunction.Unique

/-! Section 7.15. Two choices of a compatible antidominant target on
the same relative wall yield naturally isomorphic wall-crossing
functors, both on the generalized central category and on all of O. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationComposition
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

open TranslationExercises
attribute [local instance] TranslationHomological.translation_left TranslationHomological.translation_right
local notation "C" => fun t => CentralCategory H Δ (Center.centralCharacter H Δ t)
local notation "incl" => fun t => centralCategoryToO H Δ (Center.centralCharacter H Δ t)
local notation "ch" => objCharacter H Δ
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
local notation "S" => TranslationIntegralEquivalence.orbitSimple H Δ
local notation "T" => TranslationFunctors.translation H Δ
local notation "compat" => Center.IntegralWeight H Δ
local notation "rev" => TranslationAdjunction.reverseCompatible H Δ
local notation "q" => rootCosetOf H

local notation "Φ" => rootSystem H
local notation "cr" => RootPairing.coroot (rootSystem H)
local notation "dom" => DominantIntegral H Δ
local notation "rep" => TranslationFunctors.representative H Δ
local notation "B" => Weight.RationalIntegralSubsystem.base H Δ
local notation "G" => generatorBasis H Δ

open TranslationRootCosetSingleWall Jantzen.Deformation
local notation "anti" => ShiftedAntidominant H Δ
local notation "reg" => ShiftedRegularAntidominant H Δ
local notation "Λ" => FiniteCharacter.integralLattice H Δ
local notation "idx" => RootPairing.weylGroupToPerm (rootSystem H)

open TranslationShuffling
local notation "Θ" => TranslationRootCosetSingleWall.wallCrossing H Δ
local notation "Θ₀" => globalCrossing H Δ
local notation "pr" => projection H Δ

theorem block_change_target (lam mu ν : Wt)
    (h : compat (mu-lam)) (k : compat (ν-mu)) (l : compat (ν-lam))
    (hr : reg lam)
    (B₁ : (system H (lam+ρ)).Base) (h₁ : InFace H Δ lam mu B₁)
    (B₂ : (system H (mu+ρ)).Base) (h₂ : InFace H Δ mu ν B₂)
    (B₃ : (system H (ν+ρ)).Base) (h₃ : InFace H Δ ν mu B₃) :
    Nonempty (Θ lam mu h ≅ Θ lam ν l) := by
  let a := T lam mu h
  let b := T mu ν k
  let c := T lam ν l
  let a' := T mu lam (rev lam mu h)
  let b' := T ν mu (rev mu ν k)
  let c' := T ν lam (rev lam ν l)
  let e := TranslationRootCosetEquivalence.equivalence H Δ (B₀) mu ν k
    (rev mu ν k) B₂ B₃ h₂ h₃
  let u : 𝟭 ((C) mu) ≅ b ⋙ b' := e.unitIso
  let A : a ⊣ a' := TranslationAdjunction.adjunction H Δ lam mu h (rev lam mu h)
  let B' : b ⊣ b' := e.toAdjunction
  let D : c ⊣ c' := TranslationAdjunction.adjunction H Δ lam ν l (rev lam ν l)
  obtain ⟨f⟩ := transitive H Δ lam mu ν h k l hr B₁ h₁ B₂ h₂
  let r : b' ⋙ a' ≅ c' := ((A.comp B').ofNatIsoLeft f).rightAdjointUniq D
  let i : a ⋙ a' ≅ (a ⋙ b) ⋙ b' ⋙ a' := Functor.isoWhiskerLeft a (Functor.isoWhiskerRight u a')
  exact ⟨i ≪≫ Functor.isoWhiskerRight f (b' ⋙ a') ≪≫ Functor.isoWhiskerLeft c r⟩

def global_block_iso (lam mu : Wt) (h : compat (mu-lam)) :
    Θ₀ lam mu h ≅ pr (χ lam) ⋙ Θ lam mu h ⋙ (incl) lam := by
  let a := pr (χ lam) ⋙ T lam mu h
  let b := T mu lam (rev lam mu h) ⋙ (incl) lam
  let e : (incl) mu ⋙ pr (χ mu) ≅ 𝟭 _ :=
    asIso (CentralProjectionHom.projectionLeft H Δ (χ mu)).counit
  exact Functor.isoWhiskerLeft a (Functor.isoWhiskerRight e b)

theorem wall_independence (lam mu ν : Wt) (h : compat (mu-lam)) (l : compat (ν-lam))
    (hr : reg lam) (ha : anti mu) (hb : anti ν)
    (D : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu D) (hg : InFace H Δ lam ν D)
    (i : D.support) (hi : (mu+ρ) (cr i.val.val) = 0)
    (hu : ∀ j : D.support, (mu+ρ) (cr j.val.val) = 0 → j=i)
    (hi' : (ν+ρ) (cr i.val.val) = 0)
    (hu' : ∀ j : D.support, (ν+ρ) (cr j.val.val) = 0 → j=i) :
    Nonempty (Θ lam mu h ≅ Θ lam ν l) ∧ Nonempty (Θ₀ lam mu h ≅ Θ₀ lam ν l) := by
  have k : compat (ν-mu) := by
    rw [show ν-mu = (ν-lam)-(mu-lam) by abel]
    exact Center.integralWeight_sub H Δ l h
  obtain ⟨B₁,h₁⟩ := anti_face H Δ mu ν ha hb k
    (shared_zero H Δ lam mu ν h D hf i hi hu hi')
  obtain ⟨B₂,h₂⟩ := anti_face H Δ ν mu hb ha (rev mu ν k)
    (shared_zero H Δ lam ν mu l D hg i hi' hu' hi)
  obtain ⟨e⟩ := block_change_target H Δ lam mu ν h k l hr D hf B₁ h₁ B₂ h₂
  exact ⟨⟨e⟩,⟨global_block_iso H Δ lam mu h ≪≫
    Functor.isoWhiskerLeft (pr (χ lam)) (Functor.isoWhiskerRight e ((incl) lam)) ≪≫
    (global_block_iso H Δ lam ν l).symm⟩⟩

end BGG.TranslationComposition
