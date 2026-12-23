import BGG.CategoryO.ParabolicExactDegrees
import BGG.Verma.ParabolicRadical

/-! Gabber–Joseph resolutions as stated in the remark of §6.5.
For a regular antidominant weight and any subset of the simple roots
of its integral system the terms are the actual finite biproducts of
Verma modules indexed by the lengths in the parabolic Weyl group. -/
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

local notation "f" => arrow H Δ lam I hr
local notation "X" => total H Δ lam I
local notation "d" => differential H Δ lam I hr
local notation "ι₀" => biproduct.ι (standard H Δ lam I)
local notation "π₀" => biproduct.π (standard H Δ lam I)
local notation "θ" => weight H Δ lam (Subtype.val (longestLabel (P) (B) I))

local notation "ε" => head H Δ lam I
local notation "Y" => topSimple H Δ lam I
local notation "J" => CentralCategory H Δ (Center.centralCharacter H Δ lam)

local notation "N" => Parabolic.rank (P) (B) I (longestLabel (P) (B) I)
local notation "lev" => RankedBiproduct.Level (Parabolic.rank (P) (B) I)
local notation "j" => RankedBiproduct.includeDegree (M) (ℓ)
local notation "p" => RankedBiproduct.projectDegree (M) (ℓ)

local notation "C₀" => term H Δ lam I
local notation "δ" => nextMap H Δ lam I hr
local notation "ε₀" => augmentation H Δ lam I

local notation "L₀" => Verma.SimpleQuotient H Δ (θ)

/-- The target of the augmented complex is the specified highest-weight simple. -/
def toSimple (n : ℕ) : (C₀ n).obj →ₗ[U] L₀ :=
  (topSimple_equiv H Δ lam I).some.toLinearMap.comp (ε₀ n).hom.hom

theorem toSimple_zero (n : ℕ) (u : (C₀ n).obj) :
    toSimple H Δ lam I n u = 0 ↔ (ε₀ n).hom.hom u = 0 :=
  (topSimple_equiv H Δ lam I).some.map_eq_zero_iff

theorem onto : Function.Surjective (toSimple H Δ lam I (N)) :=
  (topSimple_equiv H Δ lam I).some.surjective.comp
    ((centralCategory_epi_iff_surjective H Δ _ (ε₀ (N))).mp (augmentation_epi H Δ lam I))

include hr in
/-- The full exact sequence with both endpoint cases and explicit highest weights. -/
theorem resolution :
    (∀ x : WI, Nonempty ((M x).obj ≃ₗ[U] V (wt x.val))) ∧
    (∃ (d' : ∀ n : ℕ, (C₀ n).obj →ₗ[U] (C₀ (n+1)).obj)
        (e : ∀ n : ℕ, (C₀ n).obj →ₗ[U] L₀),
      (∀ n, (d' (n+1)).comp (d' n) = 0) ∧
      (0 < N → Function.Injective (d' 0)) ∧
      (∀ n, n + 1 < N → Function.Exact (d' n) (d' (n+1))) ∧
      (∀ n, n + 1 = N → Function.Exact (d' n) (e (n+1))) ∧
      (0 = N → Function.Injective (e 0)) ∧ Function.Surjective (e (N))) ∧
    Verma.properVermaSum H Δ (θ) = Verma.maximalSubmodule H Δ (θ) := by
  refine ⟨standard_equiv H Δ lam I,?_,parabolic_radical H Δ lam I hr⟩
  refine ⟨fun n => (δ n).hom.hom,toSimple H Δ lam I,?_,
    first_injective H Δ lam I hr,exact_interior H Δ lam I hr,?_,?_,onto H Δ lam I⟩
  · intro n
    exact congrArg (fun r => r.hom.hom) (successive H Δ lam I hr n)
  · intro n hn u
    exact (toSimple_zero H Δ lam I _ u).trans (exact_last H Δ lam I hr n hn u)
  · intro hn
    exact (topSimple_equiv H Δ lam I).some.injective.comp (empty_injective H Δ lam I hr hn)

end BGG.GabberJoseph
