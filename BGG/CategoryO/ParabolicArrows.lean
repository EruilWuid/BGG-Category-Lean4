import BGG.CategoryO.ParabolicWallSurvival
import BGG.Verma.HomDimension

/-! Choose maps into the longest-label Verma and normalize all cover
maps by comparison in that common target. -/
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

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
local notation "M" => standard H Δ lam I
local notation "ν" => fun x : Parabolic.subgroup (P) (B) I =>
  Center.dotAction H Δ (Subtype.val (lift H Δ lam (Subtype.val x))) lam


include hr in
theorem has_anchor (x : WI) : Verma.Embeds H Δ ((ν) x) ((ν) (wI)) := by
  have he := embed_top H Δ lam I hr x
  rw [weight_eq,weight_eq] at he
  exact he

def anchor (hr : reg lam) (x : WI) : M x ⟶ M (wI) :=
  ObjectProperty.homMk (ModuleCat.ofHom (has_anchor H Δ lam I hr x).choose)

local notation "a" => anchor H Δ lam I hr

instance anchor_mono (x : WI) : Mono (a x) :=
  (centralCategory_mono_iff_injective H Δ _ (a x)).mpr
    (has_anchor H Δ lam I hr x).choose_spec

theorem anchor_ne_zero (x : WI) : a x ≠ 0 := by
  intro he
  have hi := (centralCategory_mono_iff_injective H Δ _ (a x)).mp inferInstance
  rw [he] at hi
  apply Verma.generator_ne_zero H Δ ((ν) x)
  exact hi rfl

theorem exists_normalized (x y : WI) (he : edge x y) :
    ∃ f : M x ⟶ M y, f ≫ a y = a x := by
  have h := Verma.strongLinkage_embeds H Δ (below_link H Δ lam I hr (Relation.ReflTransGen.single he.1))
  rw [weight_eq,weight_eq] at h
  obtain ⟨f,hf⟩ := h
  let j₀ : V ((ν) y) →ₗ[U] V ((ν) (wI)) := (a y).hom.hom
  let d : V ((ν) x) →ₗ[U] V ((ν) (wI)) := (a x).hom.hom
  have hg : Function.Injective j₀ := (centralCategory_mono_iff_injective H Δ _ (a y)).mp inferInstance
  have hn : j₀.comp f ≠ 0 := by
    intro hz
    have hi : Function.Injective (j₀.comp f) := hg.comp hf
    apply Verma.generator_ne_zero H Δ ((ν) x)
    apply hi
    rw [hz];rfl
  obtain ⟨r,heq⟩ := Verma.hom_eq_scalar_of_ne_zero H Δ _ _ (j₀.comp f) hn d
  refine ⟨ObjectProperty.homMk (ModuleCat.ofHom (r • f)),?_⟩
  apply ObjectProperty.hom_ext;apply ModuleCat.hom_ext
  change j₀.comp (r • f) = d
  rw [heq]
  apply LinearMap.ext
  intro z
  exact (j₀.restrictScalars K).map_smul r _

def normalized (hr : reg lam) (x y : WI) (he : edge x y) : M x ⟶ M y :=
  (exists_normalized H Δ lam I hr x y he).choose

theorem normalized_anchor (x y : WI) (he : edge x y) :
    normalized H Δ lam I hr x y he ≫ a y = a x :=
  (exists_normalized H Δ lam I hr x y he).choose_spec

def signs (x y : WI) : K :=
  (incidence (P) (B) I K).choose x y

omit [IsAlgClosed K] in
theorem signs_spec :
    (∀ x y, BruhatMatching.Signed (edge x y) (signs H Δ lam I x y)) ∧
      BruhatMatching.SquareZero (signs H Δ lam I) :=
  (incidence (P) (B) I K).choose_spec

end BGG.GabberJoseph
