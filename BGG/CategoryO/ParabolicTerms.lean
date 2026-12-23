import BGG.CategoryO.ParabolicTotalExact
import BGG.CategoryO.RankedDifferential

/-! The length slices of the total Verma sum, the maps between
successive ranks and the augmentation to the actual simple quotient. -/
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


abbrev term (n : ℕ) : C := RankedBiproduct.term (M) (ℓ) n

def nextMap (n : ℕ) : term H Δ lam I n ⟶ term H Δ lam I (n+1) :=
  RankedBiproduct.differential (M) (ℓ) (d) n

def augmentation (n : ℕ) : term H Δ lam I n ⟶ (Y) := j n ≫ (ε)

local notation "C₀" => term H Δ lam I
local notation "δ" => nextMap H Δ lam I hr
local notation "ε₀" => augmentation H Δ lam I

theorem support (x y : WI) (hn : ℓ y ≠ ℓ x + 1) : ι₀ x ≫ (d) ≫ π₀ y = 0 := by
  rw [component,arrow_zero H Δ lam I hr _ _ (fun h => hn h.2)]

theorem successive (n : ℕ) : δ n ≫ δ (n+1) = 0 :=
  RankedBiproduct.squared (M) (ℓ) (d) (support H Δ lam I hr) (squared H Δ lam I hr) n

theorem into_total (n : ℕ) : δ n ≫ j (n+1) = j n ≫ (d) :=
  RankedBiproduct.insert_output (M) (ℓ) (d) (support H Δ lam I hr) n

theorem from_total (n : ℕ) : p n ≫ δ n = (d) ≫ p (n+1) :=
  RankedBiproduct.project_input (M) (ℓ) (d) (support H Δ lam I hr) n

theorem end_cycle (n : ℕ) (hn : n = N) : j n ≫ (d) = 0 := by
  subst n
  exact RankedBiproduct.above_last (M) (ℓ) (d) (support H Δ lam I hr) (N)
    (bound (P) (B) I)

theorem low_augmentation (n : ℕ) (hn : n < N) : ε₀ n = 0 := by
  rw [augmentation,head,← Category.assoc,RankedBiproduct.include_other _ _ _ _ hn.ne',zero_comp]

theorem next_augmentation (n : ℕ) : δ n ≫ ε₀ (n+1) = 0 := by
  rw [augmentation,← Category.assoc,into_total,Category.assoc,boundaries_killed,comp_zero]

theorem last_inclusion : π₀ (wI) ≫ ι₀ (wI) ≫ (ε) = (ε) := by
  rw [head,← Category.assoc (ι₀ _),biproduct.ι_π_self,Category.id_comp]

theorem augmentation_epi : Epi (ε₀ (N)) := by
  let e := (biproduct.ι (RankedBiproduct.family (M) (ℓ) (N)) ⟨wI,rfl⟩)
  have he : e ≫ ε₀ (N) = topQuotient H Δ lam I := by
    rw [augmentation,← Category.assoc]
    change (biproduct.ι _ _ ≫ _) ≫ _ = _
    rw [RankedBiproduct.insert_leg,head,← Category.assoc,biproduct.ι_π_self,Category.id_comp]
  let : Epi (e ≫ ε₀ (N)) := by rw [he];infer_instance
  exact epi_of_epi e _

theorem bottom_term : Nonempty (C₀ 0 ≅ M 1) := by
  have he := RankedBiproduct.single_level (M) (ℓ) 1
    (fun y hy => rank_zero (P) (B) I y (hy.trans (rank_one (P) (B) I)))
  rw [rank_one] at he
  exact he

theorem top_term : Nonempty (C₀ (N) ≅ M (wI)) :=
  RankedBiproduct.single_level (M) (ℓ) (wI) (fun _ hy => unique_top (P) (B) I hy.ge)

end BGG.GabberJoseph
