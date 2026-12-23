import BGG.CategoryO.TranslationLocalComparison
import BGG.CategoryO.TranslationDeepFacet

/-! Natural transitivity of nested translations with regular antidominant
source, including all root cosets in the generalized central category.
This strengthens the character identity used in §7.8 for this source. -/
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


variable (lam mu ν : H →ₗ[K] K)
  (h : Center.IntegralWeight H Δ (mu-lam)) (k : Center.IntegralWeight H Δ (ν-mu))
  (l : Center.IntegralWeight H Δ (ν-lam))
  (hr : ShiftedRegularAntidominant H Δ lam)
  (B₁ : (system H (lam+Center.rho H Δ)).Base) (h₁ : InFace H Δ lam mu B₁)
  (B₂ : (system H (mu+Center.rho H Δ)).Base) (h₂ : InFace H Δ mu ν B₂)
local notation "F" => T lam mu h
local notation "G₂" => T mu ν k
local notation "H₃" => T lam ν l

include h₁ h₂ hr in
theorem on_coset (v : W) (hv : anti (dot v.val lam)) :
    let P := part H Δ lam (q (dot v.val lam))
    Nonempty (P ⋙ (F) ⋙ (G₂) ≅ P ⋙ (H₃)) := by
  obtain ⟨n,ha,hb,hc⟩ := deep_dominant H Δ lam mu ν v h l
  let t := deep H Δ lam v n
  have ht := deep_bottom H Δ lam v hv n
  obtain ⟨⟨D,hD⟩,⟨E,hE⟩⟩ := deep_faces H Δ lam hr v hv n
  let hl : compat (lam-t) := deep_integral H Δ lam v n
  let hl' := rev t lam hl
  let hm := compatible_trans H Δ t lam mu hl h
  let hn := compatible_trans H Δ t lam ν hl l
  have hμ := inFace_trans H Δ t lam mu h E hE B₁ h₁
  have hν := inFace_trans H Δ lam mu ν k B₁ h₁ B₂ h₂
  obtain ⟨a⟩ := local_comparison H Δ lam t lam mu v ht hl' hl h hm D hD E hE B₁ h₁ ha hb
  obtain ⟨b⟩ := local_comparison H Δ lam t lam ν v ht hl' hl l hn D hD E hE B₁ hν ha hc
  obtain ⟨c⟩ := local_comparison H Δ lam t mu ν v ht hl' hm k hn D hD E hμ B₂ h₂ hb hc
  let P := part H Δ lam (q (dot v.val lam))
  let e := TranslationRootCosetEquivalence.equivalence H Δ (B₀) lam t hl' hl D E hD hE
  let u : 𝟭 ((C) lam) ≅ T lam t hl' ⋙ T t lam hl := e.unitIso
  let ue := Functor.isoWhiskerLeft P u
  let a₀ : P ⋙ (F) ≅ P ⋙ T lam t hl' ⋙ T t mu hm :=
    Functor.isoWhiskerRight ue (F) ≪≫ a
  let b₀ : P ⋙ (H₃) ≅ P ⋙ T lam t hl' ⋙ T t ν hn :=
    Functor.isoWhiskerRight ue (H₃) ≪≫ b
  exact ⟨Functor.isoWhiskerRight a₀ (G₂) ≪≫ c ≪≫ b₀.symm⟩

include h₁ h₂ hr in
theorem transitive : Nonempty ((F) ⋙ (G₂) ≅ (H₃)) := by
  apply glue H Δ lam ν
  intro r
  obtain ⟨v,hv,hv'⟩ := choose_bottom H Δ lam r
  rw [← hv]
  exact on_coset H Δ lam mu ν h k l hr B₁ h₁ B₂ h₂ v hv'

end BGG.TranslationComposition
