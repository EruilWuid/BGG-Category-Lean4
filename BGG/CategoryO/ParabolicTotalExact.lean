import BGG.CategoryO.ParabolicHomology
import BGG.CategoryO.ParabolicSupport
import BGG.CategoryO.MultiplicityZero

/-! Vanishing of the augmented homology. A hypothetical factor would
survive some wall unless it were the longest simple. That last simple
has multiplicity zero in the kernel of the augmentation. -/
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
local notation "Z" => cycles H Δ lam I hr
local notation "Z₀" => cycleObj H Δ lam I hr
local notation "Q" => homology H Δ lam I hr


theorem homology_subsingleton : Subsingleton (Q).obj := by
  let : IsNoetherianRing U := enveloping_isNoetherianRing
  let R := (ε).hom.hom.ker
  let b : (Z₀).obj →ₗ[U] R := Submodule.inclusion (show (Z) ≤ R from inf_le_right)
  have hb : Function.Injective b := Submodule.inclusion_injective _
  let p := quotient H Δ lam I hr
  have hp := (centralCategory_epi_iff_surjective H Δ _ p).mp inferInstance
  apply (Q).property.1.subsingleton_of_characterMultiplicity_zero H Δ
  intro z
  have hn := characterMultiplicity_nonneg H Δ (Q).property.1 z
  apply le_antisymm _ hn
  by_contra! h
  have hz : 0 < fct (Z₀).property.1 z :=
    h.trans_le (multiplicity_le_of_surjective H Δ (Z₀).property.1 (Q).property.1 p.hom.hom hp z)
  have hx : 0 < fct (X).property.1 z :=
    hz.trans_le (characterMultiplicity_le_of_injective H Δ (Z₀).property.1 (X).property.1
      (Z).subtype (Z).subtype_injective z)
  obtain ⟨x,rfl⟩ := total_support H Δ lam I hr z hx
  by_cases he : x = wI
  · subst x
    have hpos := hz.trans_le (characterMultiplicity_le_of_injective H Δ (Z₀).property.1
      ((X).property.1.submodule R) b hb (θ))
    rw [head_kernel_missing H Δ lam I hr] at hpos
    exact (lt_irrefl _ hpos).elim
  · rw [zero_off_top H Δ lam I hr x he] at h
    exact lt_irrefl _ h

theorem total_exact (u : (X).obj) :
    (d).hom.hom u = 0 ∧ (ε).hom.hom u = 0 ↔ ∃ z, (d).hom.hom z = u := by
  constructor
  · rintro ⟨hu,he⟩
    exact exact_of_trivial H Δ lam I hr (homology_subsingleton H Δ lam I hr) u hu he
  · rintro ⟨z,rfl⟩
    exact boundary_mem H Δ lam I hr z

end BGG.GabberJoseph
