import BGG.CategoryO.TranslationWallIndependence
import BGG.CategoryO.JointTranslation

/-! Restriction of the comparison isomorphisms to the actual joint
blocks, keeping the labels of nonintegral central characters separate. -/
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


local notation "J" => TranslationBlockClasses.jointTranslation H Δ
local notation "propB" => TranslationRootCosetBlock.property H Δ
local notation "blk" => TranslationRootCosetBlock.Block H Δ

theorem joint_transitive (lam mu ν : Wt)
    (h : compat (mu-lam)) (k : compat (ν-mu)) (l : compat (ν-lam))
    (hr : reg lam)
    (B₁ : (system H (lam+ρ)).Base) (h₁ : InFace H Δ lam mu B₁)
    (B₂ : (system H (mu+ρ)).Base) (h₂ : InFace H Δ mu ν B₂) :
    Nonempty (J lam mu h ⋙ J mu ν k ≅ J lam ν l) := by
  obtain ⟨e⟩ := transitive H Δ lam mu ν h k l hr B₁ h₁ B₂ h₂
  refine ⟨NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (e.app X.obj)) ?_⟩
  intro X Y f
  exact ObjectProperty.hom_ext (propB ν) (e.hom.naturality f.hom)

def jointWall (lam mu : Wt) (h : compat (mu-lam)) : blk lam ⥤ blk lam :=
  J lam mu h ⋙ J mu lam (rev lam mu h)

theorem joint_wall_independence (lam mu ν : Wt) (h : compat (mu-lam)) (l : compat (ν-lam))
    (hr : reg lam) (ha : anti mu) (hb : anti ν)
    (D : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu D) (hg : InFace H Δ lam ν D)
    (i : D.support) (hi : (mu+ρ) (cr i.val.val) = 0)
    (hu : ∀ j : D.support, (mu+ρ) (cr j.val.val) = 0 → j=i)
    (hi' : (ν+ρ) (cr i.val.val) = 0)
    (hu' : ∀ j : D.support, (ν+ρ) (cr j.val.val) = 0 → j=i) :
    Nonempty (jointWall H Δ lam mu h ≅ jointWall H Δ lam ν l) := by
  obtain ⟨e⟩ := (wall_independence H Δ lam mu ν h l hr ha hb D hf hg i hi hu hi' hu').1
  refine ⟨NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (e.app X.obj)) ?_⟩
  intro X Y f
  exact ObjectProperty.hom_ext (propB lam) (e.hom.naturality f.hom)

end BGG.TranslationComposition
