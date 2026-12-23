import BGG.CategoryO.ParabolicDifferential
import BGG.Verma.SimpleHom

/-! The canonical augmentation from the longest summand. It kills
every boundary and its summand consists entirely of cycles. -/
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


def topSimple : C :=
  centralSimple H Δ (χ lam) ((ν) (wI))
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (lt₀ (g (wI).val)) lam))

local notation "Y" => topSimple H Δ lam I

def topQuotient : M (wI) ⟶ (Y) :=
  ObjectProperty.homMk (ModuleCat.ofHom (Verma.maximalSubmodule H Δ ((ν) (wI))).mkQ)

instance topQuotient_epi : Epi (topQuotient H Δ lam I) :=
  (centralCategory_epi_iff_surjective H Δ _ _).mpr
    (Verma.maximalSubmodule H Δ ((ν) (wI))).mkQ_surjective

def head : (X) ⟶ (Y) := π₀ (wI) ≫ topQuotient H Δ lam I

instance head_epi : Epi (head H Δ lam I) := by
  unfold head
  infer_instance

theorem topSimple_equiv : Nonempty ((Y).obj ≃ₗ[U] Verma.SimpleQuotient H Δ (θ)) := by
  rw [weight_eq]
  exact ⟨LinearEquiv.refl _ _⟩

theorem head_character :
    fct (Y).property.1 (θ) = 1 := by
  obtain ⟨e⟩ := topSimple_equiv H Δ lam I
  have he : fct (Y).property.1 = fct (Verma.simpleQuotient_isInCategoryO H Δ (θ)) := by
    unfold characterMultiplicity
    congr 1
    exact Subtype.ext (formalCharacter_eq_of_equiv (H:=H) e)
  rw [he,characterMultiplicity_simple,Finsupp.single_eq_same]

theorem head_after_arrow (x : WI) :
    f x (wI) ≫ topQuotient H Δ lam I = 0 := by
  by_cases hx : x = wI
  · subst x
    have hn : ¬edge (wI) (wI) := fun h =>
      (lt_irrefl _) (step_strict (P) (B) I h.1)
    rw [arrow_zero H Δ lam I hr _ _ hn,zero_comp]
  · have hn := distinct H Δ lam I hr hx
    rw [weight_eq,weight_eq] at hn
    apply ObjectProperty.hom_ext;apply ModuleCat.hom_ext
    exact Verma.hom_simple_eq_zero_of_ne H Δ _ _ hn
      ((Verma.maximalSubmodule H Δ ((ν) (wI))).mkQ.comp (f x (wI)).hom.hom)

theorem boundaries_killed : (d) ≫ head H Δ lam I = 0 := by
  apply biproduct.hom_ext' _ _
  intro x
  rw [head,← Category.assoc (d),← Category.assoc (ι₀ x),
    component,head_after_arrow,comp_zero]

theorem top_is_cycle : ι₀ (wI) ≫ (d) = 0 := by
  apply biproduct.hom_ext _ _
  intro x
  have hn : ¬edge (wI) x := fun h =>
    (not_lt_of_ge (bound (P) (B) I x)) (step_strict (P) (B) I h.1)
  rw [Category.assoc,component,arrow_zero H Δ lam I hr _ _ hn,zero_comp]

end BGG.GabberJoseph
