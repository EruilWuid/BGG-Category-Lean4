import BGG.CategoryO.ParabolicAugmentation
import BGG.CategoryO.BiproductMultiplicity

/-! Composition factors of the total Verma sum are indexed by the
parabolic subgroup. The longest simple occurs exactly once and has
already been used by the augmentation. -/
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

open TranslationWallPairedMultiplicity
local instance noetherianU : IsNoetherianRing U := enveloping_isNoetherianRing

theorem standard_sum (η : Wt) :
    fct (X).property.1 η = ∑ x : WI, fct (Verma.isInCategoryO H Δ (wt x.val)) η := by
  rw [total,BiproductMultiplicity.sum]
  exact Finset.sum_congr rfl fun x _ =>
    DFunLike.congr_fun (standard_character H Δ lam I x) _

include hr in
theorem total_support (z : Wt) (hz : 0 < fct (X).property.1 z) :
    ∃ x : WI, wt x.val = z := by
  rw [standard_sum] at hz
  obtain ⟨y,_,hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz.ne'
  have hy := lt_of_le_of_ne (characterMultiplicity_nonneg H Δ (Verma.isInCategoryO H Δ (wt y.val)) z)
    hy'.symm
  obtain ⟨x,hx,_⟩ := (factors H Δ lam I hr z y).mp hy
  exact ⟨x,hx⟩

include hr in
theorem top_once : fct (X).property.1 (θ) = 1 := by
  rw [standard_sum,Finset.sum_eq_single (wI)]
  · exact Verma.characterMultiplicity_highest H Δ _
  · intro y _ hne
    have hn := characterMultiplicity_nonneg H Δ (Verma.isInCategoryO H Δ (wt y.val)) (θ)
    apply le_antisymm _ hn
    by_contra! h
    obtain ⟨x,hx,hxy⟩ := (factors H Δ lam I hr (θ) y).mp h
    have ht : x = wI := Subtype.ext (weight_injective H Δ lam hr hx)
    subst x
    obtain e|e := below_rank (P) (B) I hxy
    · exact hne e.symm
    · exact (not_lt_of_ge (bound (P) (B) I y)) e
  · simp

include hr in
theorem head_kernel_missing :
    fct ((X).property.1.submodule (ε).hom.hom.ker) (θ) = 0 := by
  let R := (ε).hom.hom.ker
  have he : Function.Exact R.subtype (ε).hom.hom := by
    intro x
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨z,rfl⟩;exact z.property⟩
  have hs := multiplicity_add_of_exact H Δ ((X).property.1.submodule R)
    (X).property.1 (Y).property.1 R.subtype (ε).hom.hom R.subtype_injective
    ((centralCategory_epi_iff_surjective H Δ _ (ε)).mp inferInstance) he (θ)
  rw [top_once H Δ lam I hr,head_character] at hs
  exact add_right_cancel (hs.symm.trans (zero_add _).symm)

end BGG.GabberJoseph
