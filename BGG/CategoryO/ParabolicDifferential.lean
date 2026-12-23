import BGG.CategoryO.ParabolicArrows
import BGG.CategoryO.BruhatDifferential

/-! The total parabolic BGG differential in the generalized central
category. Each selected wall contracts its translated complex. -/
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

open BruhatMatching
local notation "a" => anchor H Δ lam I hr
local notation "c₀" => signs H Δ lam I


def arrow (hr : reg lam) (x y : WI) : M x ⟶ M y :=
  if he : edge x y then c₀ x y • normalized H Δ lam I hr x y he else 0

local notation "f" => arrow H Δ lam I hr

theorem arrow_component (x y : WI) : f x y ≫ a y = c₀ x y • a x := by
  by_cases he : edge x y
  · rw [arrow,dite_eq_left he,Linear.smul_comp,normalized_anchor]
  · rw [arrow,dite_eq_right he,zero_comp,((signs_spec H Δ lam I).1 x y).2 he,zero_smul]

theorem arrow_zero (x y : WI) (hn : ¬ edge x y) : f x y = 0 := dite_eq_right hn

theorem arrow_mono (x y : WI) (he : edge x y) : Mono (f x y) := by
  constructor
  intro Z u v huv
  apply (cancel_mono (a x)).mp
  have hh := congrArg (fun r => r ≫ a y) huv
  rw [Category.assoc,Category.assoc,arrow_component,Linear.comp_smul,Linear.comp_smul] at hh
  rcases ((signs_spec H Δ lam I).1 x y).1 he with h|h <;>
    simpa only [h,one_smul,neg_one_smul,neg_inj] using hh

def total : C := ⨁ (M)

def differential (hr : reg lam) : total H Δ lam I ⟶ total H Δ lam I :=
  totalMap (M) (arrow H Δ lam I hr)

local notation "d" => differential H Δ lam I hr

theorem component (x y : WI) :
    biproduct.ι (M) x ≫ (d) ≫ biproduct.π (M) y = f x y :=
  total_component _ _ _ _

theorem squared : (d) ≫ (d) = 0 :=
  signed_square (M) (f) (a) (c₀) (signs_spec H Δ lam I).2 (arrow_component H Δ lam I hr)

theorem translated_contractible (i : I) (c : Wall H Δ lam i.val) :
    let F := T c.target c.integral
    ∃ k, F.map (d) ≫ k + k ≫ F.map (d) = 𝟙 _ := by
  apply mapped_contraction (M) (f) (matching (P) (B) I i) (T c.target c.integral)
    (squared H Δ lam I hr) (arrow_zero H Δ lam I hr)
  intro x hx
  let : Mono (f x (x*s i)) := arrow_mono H Δ lam I hr x (x*s i) hx
  exact matched_iso H Δ lam I i c x (f x (x*s i))

end BGG.GabberJoseph
