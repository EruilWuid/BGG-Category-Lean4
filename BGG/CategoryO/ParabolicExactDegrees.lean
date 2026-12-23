import BGG.CategoryO.ParabolicTerms

/-! Exactness of the parabolic Verma sequence in every length degree.
The end conditions also cover the parabolic subgroup with no generators. -/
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


theorem retract_apply (n : ℕ) (u : (C₀ n).obj) :
    (p n).hom.hom ((j n).hom.hom u) = u :=
  DFunLike.congr_fun (congrArg (fun z => z.hom.hom)
    (RankedBiproduct.degree_retract (M) (ℓ) n)) u

theorem cycle_apply (n : ℕ) (u : (C₀ n).obj) (hu : (δ n).hom.hom u = 0) :
    (d).hom.hom ((j n).hom.hom u) = 0 := by
  have he : (d).hom.hom ((j n).hom.hom u) = (j (n+1)).hom.hom ((δ n).hom.hom u) :=
    DFunLike.congr_fun (congrArg (fun z => z.hom.hom) (into_total H Δ lam I hr n).symm) u
  rw [he,hu,map_zero]

theorem primitive_at (n : ℕ) (u : (C₀ n).obj)
    (hu : (d).hom.hom ((j n).hom.hom u) = 0) (he : (ε₀ n).hom.hom u = 0) :
    ∃ z, (d).hom.hom z = (j n).hom.hom u :=
  (total_exact H Δ lam I hr _).mp ⟨hu,he⟩

theorem bottom_vanishes (u : (C₀ 0).obj)
    (hu : (d).hom.hom ((j 0).hom.hom u) = 0) (he : (ε₀ 0).hom.hom u = 0) : u = 0 := by
  obtain ⟨z,hz⟩ := primitive_at H Δ lam I hr 0 u hu he
  have ht := RankedBiproduct.project_zero (M) (ℓ) (d) (support H Δ lam I hr)
  have he' : (p 0).hom.hom ((d).hom.hom z) = 0 :=
    DFunLike.congr_fun (congrArg (fun r => r.hom.hom) ht) z
  rw [hz,retract_apply] at he'
  exact he'

theorem exact_at (n : ℕ) (u : (C₀ (n+1)).obj)
    (hu : (d).hom.hom ((j (n+1)).hom.hom u) = 0) (he : (ε₀ (n+1)).hom.hom u = 0) :
    ∃ v, (δ n).hom.hom v = u := by
  obtain ⟨z,hz⟩ := primitive_at H Δ lam I hr (n+1) u hu he
  refine ⟨(p n).hom.hom z,?_⟩
  have ht : (δ n).hom.hom ((p n).hom.hom z) = (p (n+1)).hom.hom ((d).hom.hom z) :=
    DFunLike.congr_fun (congrArg (fun r => r.hom.hom) (from_total H Δ lam I hr n)) z
  rw [ht,hz,retract_apply]

theorem first_injective (hn : 0 < N) : Function.Injective (δ 0).hom.hom := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  exact bottom_vanishes H Δ lam I hr u (cycle_apply H Δ lam I hr 0 u hu)
    (by rw [low_augmentation H Δ lam I 0 hn];rfl)

theorem exact_interior (n : ℕ) (hn : n+1 < N) :
    Function.Exact (δ n).hom.hom (δ (n+1)).hom.hom := by
  intro u
  constructor
  · intro hu
    exact exact_at H Δ lam I hr n u (cycle_apply H Δ lam I hr (n+1) u hu)
      (by rw [low_augmentation H Δ lam I (n+1) hn];rfl)
  · rintro ⟨z,rfl⟩
    exact DFunLike.congr_fun (congrArg (fun r => r.hom.hom) (successive H Δ lam I hr n)) z

theorem exact_last (n : ℕ) (hn : n+1 = N) :
    Function.Exact (δ n).hom.hom (ε₀ (n+1)).hom.hom := by
  intro u
  constructor
  · intro he
    exact exact_at H Δ lam I hr n u
      (DFunLike.congr_fun (congrArg (fun r => r.hom.hom) (end_cycle H Δ lam I hr _ hn)) u) he
  · rintro ⟨z,rfl⟩
    exact DFunLike.congr_fun (congrArg (fun r => r.hom.hom) (next_augmentation H Δ lam I hr n)) z

include hr in
theorem empty_injective (hn : 0 = N) : Function.Injective (ε₀ 0).hom.hom := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  exact bottom_vanishes H Δ lam I hr u
    (DFunLike.congr_fun (congrArg (fun r => r.hom.hom) (end_cycle H Δ lam I hr _ hn)) u) hu

end BGG.GabberJoseph
