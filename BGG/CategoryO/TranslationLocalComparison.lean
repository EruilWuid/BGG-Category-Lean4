import BGG.CategoryO.TranslationComparisonVector
import BGG.CategoryO.CentralCosetGlue
import BGG.CategoryO.TranslationVermaNonzero

/-! After a suitable change of regular source, the contraction
comparison is invertible on one full coset restriction. -/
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


omit [IsAlgClosed K] in
theorem dot_coset_shift (lam t : Wt) (h : compat (t-lam)) (w : W) :
    q (dot w.val t) = q (t-lam) + q (dot w.val lam) := by
  have he : q (w • (t-lam)) = q (t-lam) :=
    (rootCosetOf_eq_iff H _ _).mpr (weyl_displacement_mem_rootLattice H Δ _ h w)
  rw [← difference_at H Δ w lam t,map_add,he]

theorem local_comparison (lam t x y : Wt) (v : W)
    (hv : ShiftedAntidominant H Δ (dot v.val t))
    (hlt : compat (t-lam)) (htx : compat (x-t)) (hxy : compat (y-x)) (hty : compat (y-t))
    (B₁ : (system H (lam+ρ)).Base) (h₁ : InFace H Δ lam t B₁)
    (B₂ : (system H (t+ρ)).Base) (h₂ : InFace H Δ t x B₂)
    (B₃ : (system H (x+ρ)).Base) (h₃ : InFace H Δ x y B₃)
    (ha : dom (v • (x-t))) (hb : dom (v • (y-t))) :
    let R := part H Δ lam (q (dot v.val lam))
    Nonempty (R ⋙ T lam t hlt ⋙ T t x htx ⋙ T x y hxy ≅ R ⋙ T lam t hlt ⋙ T t y hty) := by
  have h₄ := inFace_trans H Δ t x y hxy B₂ h₂ B₃ h₃
  obtain ⟨a,hn⟩ := comparison_exists H Δ t x y htx hxy hty v ha hb
  apply on_part H Δ lam y _ (Functor.whiskerLeft (T lam t hlt) a)
  intro w hw
  obtain ⟨e₁⟩ := TranslationRootCosetVerma.translated_verma H Δ (B₀) lam t hlt B₁ h₁ w
  obtain ⟨e₂⟩ := TranslationRootCosetVerma.translated_verma H Δ (B₀) t x htx B₂ h₂ w
  obtain ⟨e₃⟩ := TranslationRootCosetVerma.translated_verma H Δ (B₀) x y hxy B₃ h₃ w
  obtain ⟨e₄⟩ := TranslationRootCosetVerma.translated_verma H Δ (B₀) t y hty B₂ h₄ w
  have he : q (dot w.val t) = q (dot v.val t) := by
    rw [dot_coset_shift H Δ lam t hlt w,dot_coset_shift H Δ lam t hlt v]
    exact congrArg (q (t-lam) + ·) hw
  exact transport_app H Δ t y a e₁ (from_bottom H Δ t y a v hv hn w he
    ((T x y hxy).mapIso e₂ ≪≫ e₃) e₄)

end BGG.TranslationComposition
