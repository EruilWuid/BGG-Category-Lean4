import BGG.CategoryO.ParabolicTotalExact
import BGG.Verma.MultiplicityFreeMaximal

/-! The maximal submodule of the longest parabolic Verma is generated
by proper embedded Verma modules, including for nonintegral sources. -/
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

local notation "η" => (ν) (wI)
local notation "R" => Verma.properVermaSum H Δ ((ν) (wI))

theorem image_in_sum (x : WI) (u : (M x).obj) :
    (f x (wI)).hom.hom u ∈ (R) := by
  by_cases he : edge x (wI)
  · have hn : x ≠ wI := by
      intro hx
      have hh := step_strict (P) (B) I he.1
      rw [hx] at hh
      exact lt_irrefl _ hh
    have ht := distinct H Δ lam I hr hn
    rw [weight_eq,weight_eq] at ht
    let a' : V ((ν) x) →ₗ[U] V (η) := (f x (wI)).hom.hom
    have hi : Function.Injective a' := (centralCategory_mono_iff_injective H Δ _ (f x (wI))).mp
      (arrow_mono H Δ lam I hr _ _ he)
    have hle : a'.range ≤ (R) :=
      le_iSup_of_le ((ν) x) (le_iSup_of_le ht (le_iSup_of_le a' (le_iSup_of_le hi le_rfl)))
    exact hle ⟨u,rfl⟩
  · rw [arrow_zero H Δ lam I hr x (wI) he]
    exact Submodule.zero_mem _

theorem boundary_in_sum (u : (X).obj) :
    (π₀ (wI)).hom.hom ((d).hom.hom u) ∈ (R) := by
  let : Epi (ModuleCat.ofHom (R).mkQ) := (ModuleCat.epi_iff_surjective _).mpr (R).mkQ_surjective
  let Q : C := ⟨ModuleCat.of U ((M (wI)).obj ⧸ (R)),
    (centralCategoryProperty H Δ (χ lam)).prop_of_epi (ModuleCat.ofHom (R).mkQ) (M (wI)).property⟩
  let r : M (wI) ⟶ Q := ObjectProperty.homMk (ModuleCat.ofHom (R).mkQ)
  have he : (d) ≫ π₀ (wI) ≫ r = 0 := by
    apply biproduct.hom_ext' _ _
    intro x
    rw [← Category.assoc (d),← Category.assoc,component,comp_zero]
    apply ObjectProperty.hom_ext;apply ModuleCat.hom_ext;apply LinearMap.ext
    intro z
    exact (Submodule.Quotient.mk_eq_zero _).mpr (image_in_sum H Δ lam I hr x z)
  exact (Submodule.Quotient.mk_eq_zero _).mp
    (DFunLike.congr_fun (congrArg (fun z => z.hom.hom) he) u)

include hr in
theorem parabolic_radical :
    Verma.properVermaSum H Δ (θ) = Verma.maximalSubmodule H Δ (θ) := by
  rw [weight_eq]
  refine le_antisymm (Verma.properVermaSum_le_maximal H Δ _) ?_
  intro u hu
  let v := (ι₀ (wI)).hom.hom u
  have hd : (d).hom.hom v = 0 :=
    DFunLike.congr_fun (congrArg (fun z => z.hom.hom) (top_is_cycle H Δ lam I hr)) u
  have hv : (π₀ (wI)).hom.hom v = u :=
    DFunLike.congr_fun (congrArg (fun z => z.hom.hom) (biproduct.ι_π_self (M) (wI))) u
  have he : (ε).hom.hom v = 0 := by
    change (Verma.maximalSubmodule H Δ (η)).mkQ ((π₀ (wI)).hom.hom v) = 0
    rw [hv]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hu
  obtain ⟨z,hz⟩ := (total_exact H Δ lam I hr v).mp ⟨hd,he⟩
  have h := boundary_in_sum H Δ lam I hr z
  rw [hz,hv] at h
  exact h

end BGG.GabberJoseph
