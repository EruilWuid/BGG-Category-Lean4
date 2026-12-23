import BGG.CategoryO.ParabolicAugmentation
import BGG.CategoryO.ContractedQuotient

/-! The quotient of augmented cycles by boundaries as an object in
the actual central category. Each wall functor kills this quotient. -/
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


def cycles : Submodule U (X).obj := (d).hom.hom.ker ⊓ (ε).hom.hom.ker

local notation "Z" => cycles H Δ lam I hr

def cycleObj : C :=
  ⟨ModuleCat.of U (Z),centralBlockProperty_submodule H Δ _ (X).obj (X).property (Z)⟩

local notation "Z₀" => cycleObj H Δ lam I hr

def cycleIncl : (Z₀) ⟶ (X) := ObjectProperty.homMk (ModuleCat.ofHom (Z).subtype)

instance cycle_mono : Mono (cycleIncl H Δ lam I hr) :=
  (centralCategory_mono_iff_injective H Δ _ _).mpr (Z).subtype_injective

theorem boundary_mem (u : (X).obj) : (d).hom.hom u ∈ (Z) := by
  constructor
  · exact DFunLike.congr_fun (congrArg (fun z => z.hom.hom) (squared H Δ lam I hr)) u
  · exact DFunLike.congr_fun (congrArg (fun z => z.hom.hom) (boundaries_killed H Δ lam I hr)) u

def toCycles : (X) ⟶ (Z₀) :=
  ObjectProperty.homMk (ModuleCat.ofHom ((d).hom.hom.codRestrict (Z) (boundary_mem H Δ lam I hr)))

local notation "a₀" => toCycles H Δ lam I hr

def homology : C := by
  let R := (a₀).hom.hom.range
  let : Epi (ModuleCat.ofHom R.mkQ) := (ModuleCat.epi_iff_surjective _).mpr R.mkQ_surjective
  exact ⟨ModuleCat.of U ((Z₀).obj ⧸ R),
    (centralCategoryProperty H Δ (χ lam)).prop_of_epi (ModuleCat.ofHom R.mkQ) (Z₀).property⟩

local notation "Q" => homology H Δ lam I hr

def quotient : (Z₀) ⟶ (Q) :=
  ObjectProperty.homMk (ModuleCat.ofHom (a₀).hom.hom.range.mkQ)

instance quotient_epi : Epi (quotient H Δ lam I hr) :=
  (centralCategory_epi_iff_surjective H Δ _ _).mpr (a₀).hom.hom.range.mkQ_surjective

theorem killed_homology (i : I) (c : Wall H Δ lam i.val) :
    IsZero ((T c.target c.integral).obj (Q)) := by
  let := TranslationHomological.translation_right H Δ lam c.target c.integral
  let := TranslationHomological.translation_left H Δ lam c.target c.integral
  refine contracted_quotient (cycleIncl H Δ lam I hr) (a₀) (d) (quotient H Δ lam I hr)
    ?_ ?_ ?_ (T c.target c.integral) (translated_contractible H Δ lam I hr i c)
  · apply ObjectProperty.hom_ext;apply ModuleCat.hom_ext;apply LinearMap.ext
    intro u
    exact u.property.1
  · apply ObjectProperty.hom_ext;apply ModuleCat.hom_ext;apply LinearMap.ext
    intro u;rfl
  · apply ObjectProperty.hom_ext;apply ModuleCat.hom_ext;apply LinearMap.ext
    intro u
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u,rfl⟩

theorem zero_off_top (x : WI) (hx : x ≠ wI) :
    fct (Q).property.1 (wt x.val) = 0 := by
  obtain ⟨i,c,hc⟩ := detected H Δ lam I hr x hx
  rw [hc]
  let R := (T c.target c.integral).obj (Q)
  have he := (IsZero.iff_id_eq_zero _).mp (killed_homology H Δ lam I hr i c)
  have hid := congrArg (fun z => z.hom.hom) he
  let : Subsingleton R.obj := subsingleton_of_forall_eq 0 (fun u => DFunLike.congr_fun hid u)
  have hz : fct R.property.1 = 0 := by
    refine characterMultiplicity_eq_list_sum H Δ R.property.1 [] ?_
    exact (R.property.1.formalCharacter_eq_zero_iff H Δ).mpr inferInstance
  rw [hz,Finsupp.zero_apply]

theorem exact_of_trivial (h : Subsingleton (Q).obj) (u : (X).obj)
    (hu : (d).hom.hom u = 0) (he : (ε).hom.hom u = 0) :
    ∃ z, (d).hom.hom z = u := by
  let v : (Z₀).obj := ⟨u,hu,he⟩
  have hv : v ∈ (a₀).hom.hom.range := (Submodule.Quotient.mk_eq_zero _).mp
    (@Subsingleton.elim _ h ((quotient H Δ lam I hr).hom.hom v) 0)
  obtain ⟨z,hz⟩ := hv
  exact ⟨z,congrArg Subtype.val hz⟩

end BGG.GabberJoseph
