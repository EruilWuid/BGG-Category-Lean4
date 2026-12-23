import BGG.CategoryO.TranslationRootCosetWallChainStart

/-! A wall-chain state admits the actual antidominant projective-injective cover. -/

noncomputable section

namespace BGG.TranslationRootCosetSingleWall

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationCharacters
open TranslationWallPairedMultiplicity Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "ξ" => lam + Center.rho H Δ
local notation "χ" => Center.centralCharacter H Δ lam
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "J" => centralCategoryToO H Δ (Center.centralCharacter H Δ lam)
local notation "τ" => Chevalley.rootAntiInvolution H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

/-- A nonzero simple quotient detects the same factor on an included submodule
if the whole module and submodule have equal multiplicity at that simple. -/
theorem simple_quotient_nonzero_on_submodule (X Y : O) (i : Y ⟶ X)
    (hi : Function.Injective i.hom.hom) (q : X ⟶ NativeVermaExtensions.simpleObj H Δ lam)
    (hq : Function.Surjective q.hom.hom)
    (hm : characterMultiplicity H Δ X.property lam = characterMultiplicity H Δ Y.property lam) :
    (q.hom.hom.comp i.hom.hom) ≠ 0 := by
  letI : IsNoetherianRing U := enveloping_isNoetherianRing
  let A := i.hom.hom.range
  let e := LinearEquiv.ofInjective i.hom.hom hi
  have he := congrArg (fun c => c lam)
    (ProjectiveMultiplicity.characterMultiplicity_equiv H Δ Y.property (X.property.submodule A) e)
  have hsum := congrArg (fun c => c lam)
    (characterMultiplicity_submodule_add_quotient H Δ X.property A)
  simp only [Finsupp.add_apply] at hsum
  have hzero : characterMultiplicity H Δ (X.property.quotient A) lam = 0 := by omega
  intro hz
  have hker : A ≤ q.hom.hom.ker := by
    rintro _ ⟨v,rfl⟩
    exact LinearMap.congr_fun hz v
  let p := A.liftQ q.hom.hom hker
  have hp : Function.Surjective p := by
    intro v
    obtain ⟨w,rfl⟩ := hq v
    exact ⟨A.mkQ w,rfl⟩
  have hle := multiplicity_le_of_surjective H Δ (X.property.quotient A)
    (Verma.simpleQuotient_isInCategoryO H Δ lam) p hp lam
  rw [hzero,characterMultiplicity_simple,Finsupp.single_eq_same] at hle
  omega

/-- A wall-chain state containing the unit label makes the actual antidominant cover injective. -/
theorem wallChain_cover_injective (B : (rationalPairing H).Base)
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0<n → ξ ((rootSystem H).coroot a) ≠ (n:K))
    (s : WallChainState H Δ lam (1 : G)) :
    Injective (ProjectiveClassification.P H Δ lam) := by
  let E := CategoryODuality.chevalleyEquivalence H Δ
  let X := (J).obj s.X
  let Y := (J).obj s.Y
  let S := NativeVermaExtensions.simpleObj H Δ lam
  let P := ProjectiveClassification.P H Δ lam
  let C := ProjectiveClassification.simpleCover H Δ lam
  let Q := E.functor.obj (Opposite.op P)
  let i : Y ⟶ X := (J).map s.inclusion
  let pr := projection H Δ χ
  letI : pr.IsLeftAdjoint := (CentralProjectionHom.projectionLeft H Δ χ).isLeftAdjoint
  letI : Projective X := (CentralProjectionHom.projectionRight H Δ χ).map_projective s.X s.projective_X
  letI : Projective P := ProjectiveClassification.P_projective H Δ lam
  letI : IsSimpleModule U S.obj := Verma.simpleQuotient_isSimple H Δ lam
  have hi : Function.Injective i.hom.hom :=
    (centralCategory_mono_iff_injective H Δ χ s.inclusion).mp s.mono_inclusion
  letI : Mono i := (categoryO_mono_iff_injective H (nPos H Δ) i).mpr hi
  have hflag := wallChain_flag_pos H Δ lam s
  have hdim : finrank K (X ⟶ S) = s.flag.multiplicity lam :=
    (Linear.homCongr K (Iso.refl X) (antidominantDualVermaIso H Δ lam ha).symm).finrank_eq.trans
      (StandardFiltration.finrank_hom_dualVerma_eq_multiplicity H Δ (τ)
        (Chevalley.rootAntiInvolution_cartan H Δ) X s.flag lam)
  obtain ⟨q,hq⟩ : ∃ q : X ⟶ S, q≠0 := by
    by_contra hn
    letI : Subsingleton (X ⟶ S) := subsingleton_of_forall_eq 0 (fun f => by
      by_contra hf
      exact hn ⟨f,hf⟩)
    rw [finrank_zero_of_subsingleton] at hdim
    omega
  have hq0 : q.hom.hom ≠ 0 := fun hz => hq (ObjectProperty.hom_ext _ (ModuleCat.hom_ext hz))
  have hqsur : Function.Surjective q.hom.hom := LinearMap.surjective_of_ne_zero hq0
  have hx := congrArg ((simpleCharacterBasis H Δ).coord lam) s.character_X
  have hy := congrArg ((simpleCharacterBasis H Δ).coord lam) s.character_Y
  rw [labelCharacter_antidominant_coord H Δ lam B ha s.labelsX] at hx
  rw [labelCharacter_antidominant_coord H Δ lam B ha s.labelsY] at hy
  have hm : characterMultiplicity H Δ X.property lam = characterMultiplicity H Δ Y.property lam :=
    hx.trans ((congrArg (fun n : ℕ => (n : ℤ)) s.sameLength).trans hy.symm)
  have hnon := simple_quotient_nonzero_on_submodule H Δ lam X Y i hi q hqsur hm
  letI : Epi C.q := (categoryO_epi_iff_surjective H (nPos H Δ) C.q).mpr C.surjective
  obtain ⟨f,hf⟩ := Projective.factors q C.q
  let a : Y ⟶ P := i ≫ f
  have hcomp : a ≫ C.q = i ≫ q := by simp only [a,Category.assoc,hf]
  have hsur : Function.Surjective ((a ≫ C.q).hom.hom) := by
    rw [hcomp]
    exact LinearMap.surjective_of_ne_zero hnon
  have ha' : Function.Surjective a.hom.hom := C.essential.surjective_of_comp H Δ a hsur
  letI : Epi a := (categoryO_epi_iff_surjective H (nPos H Δ) a).mpr ha'
  letI : Mono a.op := CategoryTheory.op_mono_of_epi a
  obtain ⟨eY⟩ := s.Y_dual
  let d : E.functor.obj (Opposite.op Y) ≅ Y := (J).mapIso eY
  let j : Q ⟶ X := E.functor.map a.op ≫ d.hom ≫ i
  have hj : Mono j := by dsimp only [j]; infer_instance
  letI : Mono j := hj
  letI : Injective (Opposite.op P) := CategoryTheory.Injective.projective_iff_injective_op.mp inferInstance
  letI : Injective Q := (E.map_injective_iff (Opposite.op P)).mpr inferInstance
  obtain ⟨r,hr⟩ := Injective.factors (𝟙 Q) j
  let hret : Retract Q X := ⟨j,r,hr⟩
  exact CategoryTheory.Injective.injective_iff_projective_op.mpr
    ((E.map_projective_iff (Opposite.op P)).mp hret.projective)

end BGG.TranslationRootCosetSingleWall

