import BGG.CategoryO.TranslationRootCosetWallAction
import BGG.CategoryO.ParabolicWall
import BGG.Verma.ParabolicLinkage
import BGG.CategoryO.TranslationVermaNonzero

/-! An ascent in the parabolic matching survives translation to the
corresponding wall. Consequently every possible composition factor
except the longest label is detected by some wall. -/
set_option Elab.async false
noncomputable section
namespace BGG.GabberJoseph
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular Weight
open Jantzen.Deformation RootWords RootWords.Parabolic
open scoped Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K
local notation "ξ" => lam + Center.rho H Δ
local notation "Φ" => rootSystem H
local notation "P" => integralRootPairing H (lam + Center.rho H Δ)
local notation "B" => integralAmbientBase H Δ (lam + Center.rho H Δ)
local notation "A" => {a : H.root // IntegralRoot H (lam + Center.rho H Δ) a}
local notation "W" => RootPairing.weylGroup (integralRootPairing H (lam + Center.rho H Δ))
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)
local notation "χ" => Center.centralCharacter H Δ
local notation "dot" => Center.dotAction H Δ
local notation "σ" => RootPairing.weylGroupToPerm (integralRootPairing H (lam + Center.rho H Δ))
local notation "t" => RootPairing.weylGroup.ofIdx (integralRootPairing H (lam + Center.rho H Δ))
local notation "reg" => ShiftedRegularAntidominant H Δ
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryO TranslationFunctors TranslationRootCosetFacet
open Weight.RationalIntegralSubsystem TranslationRootCosetUpperClosure TranslationRootCosetSingleWall
open Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
attribute [local instance] RationalIntegralSubsystem.integralAnisotropic
local notation "subsys" => system H (lam + Center.rho H Δ)
local notation "g" => lift H Δ lam
local notation "wt" => weight H Δ lam
local notation "lt₀" => TranslationRootCosetUpperClosure.label H Δ lam
local notation "B₀" => RationalRootBaseTransport.base (rootSystem H) Δ

variable (I : Finset (integralAmbientBase H Δ (lam + Center.rho H Δ)).support)
local notation "WI" => Parabolic.subgroup (P) (B) I
local notation "ℓ" => Parabolic.rank (P) (B) I
local notation "edge" => Parabolic.Cover (P) (B) I
local notation "step" => Parabolic.Step (P) (B) I
local notation "below" => Parabolic.Below (P) (B) I
local notation "wI" => longestLabel (P) (B) I
local notation "s" => Parabolic.generator (P) (B) I
local notation "V" => Verma.Space H Δ
local notation "SL" => Verma.StrongLinkage H Δ
local notation "ST" => Verma.StrongLinkageStep H Δ
variable (hr : ShiftedRegularAntidominant H Δ lam)

local notation "D" => chamber H Δ lam
local notation "C" => CentralCategory H Δ (Center.centralCharacter H Δ lam)
local notation "T" => translation H Δ lam
local notation "M₀" => TranslationVermaFiltration.orbitVerma H Δ lam
local notation "fct" => characterMultiplicity H Δ


include hr in
theorem survives_ascent (i : I) (c : Wall H Δ lam i.val) (x : WI) (hx : edge x (x*s i)) :
    upperWalls H Δ lam c.target (g x.val) := by
  apply upperWalls_of_maximal H Δ lam c.target (g x.val)
  intro v hv he
  change SL (dot v.val lam) (dot (g x.val).val lam) at hv
  rw [← weight_eq] at hv
  obtain ⟨y,hy,hxy⟩ := link_below H Δ lam I hr hv x rfl
  rw [weight_eq] at hy
  have he' : dot (g y.val).val c.target = dot (g x.val).val c.target :=
    (TranslationRootCosetFaceSign.dot_eq_target_of_source H Δ lam c.target (D) c.face
      (lt₀ (g y.val)) v hy).trans he
  obtain h|h := (wall_fiber H Δ lam i.val c x.val y.val).mp he'
  · rw [h] at hy
    exact hy.symm
  · have hh : y = x*s i := Subtype.ext h
    have hu := step_strict (P) (B) I hx.1
    rw [← hh] at hu
    obtain h'|h' := below_rank (P) (B) I hxy
    · rw [h'] at hu
      exact (lt_irrefl _ hu).elim
    · exact (not_lt_of_ge h'.le hu).elim

include hr in
theorem detected (x : WI) (hx : x ≠ wI) :
    ∃ (i : I) (c : Wall H Δ lam i.val), ∀ Y : C,
      fct Y.property.1 (wt x.val) =
        fct ((T c.target c.integral).obj Y).property.1 (dot (g x.val).val c.target) := by
  obtain ⟨i,hi⟩ := ascent (P) (B) I hx
  obtain ⟨c⟩ := has_wall H Δ lam hr i.val
  refine ⟨i,c,fun Y => ?_⟩
  rw [weight_eq]
  exact multiplicity_preserved H Δ lam c.target (B₀) c.integral (D) c.face (g x.val)
    (survives_ascent H Δ lam I hr i c x hi) Y

def standard (x : WI) : C := M₀ (lt₀ (g x.val))

theorem standard_equiv (x : WI) :
    Nonempty ((standard H Δ lam I x).obj ≃ₗ[U] V (wt x.val)) := by
  rw [weight_eq]
  exact ⟨LinearEquiv.refl _ _⟩

theorem standard_character (x : WI) :
    fct (standard H Δ lam I x).property.1 = fct (Verma.isInCategoryO H Δ (wt x.val)) := by
  obtain ⟨e⟩ := standard_equiv H Δ lam I x
  unfold characterMultiplicity
  congr 1
  exact Subtype.ext (formalCharacter_eq_of_equiv (H:=H) e)

theorem matched_iso (i : I) (c : Wall H Δ lam i.val) (x : WI)
    (f : standard H Δ lam I x ⟶ standard H Δ lam I (x*s i)) [Mono f] :
    IsIso ((T c.target c.integral).map f) := by
  let R := T c.target c.integral
  let := TranslationHomological.translation_right H Δ lam c.target c.integral
  have ev (w : WI) := TranslationRootCosetVerma.translated_verma H Δ (B₀) lam c.target
    c.integral (D) c.face (lt₀ (g w.val))
  obtain ⟨e⟩ := ev x
  obtain ⟨d⟩ := ev (x*s i)
  have he : dot (g (x*s i).val).val c.target = dot (g x.val).val c.target :=
    (wall_fiber H Δ lam i.val c x.val (x*s i).val).mpr (Or.inr rfl)
  let d' := d ≪≫ eqToIso (targetVerma_eq H Δ lam c.target (g (x*s i).val) (g x.val) he)
  refine TranslationComposition.iso_between_vermas H Δ c.target (lt₀ (g x.val)) e d' _ ?_
  intro hz
  have hi := (centralCategory_mono_iff_injective H Δ _ (R.map f)).mp inferInstance
  have hs : Subsingleton (R.obj (standard H Δ lam I x)).obj := by
    refine ⟨fun u v => hi ?_⟩
    change ((T c.target c.integral).map f).hom.hom u = ((T c.target c.integral).map f).hom.hom v
    rw [hz];rfl
  have hi' := (centralCategory_mono_iff_injective H Δ _ e.inv).mp inferInstance
  apply Verma.generator_ne_zero H Δ (dot (g x.val).val c.target)
  exact hi' (@Subsingleton.elim _ hs _ _)

end BGG.GabberJoseph
