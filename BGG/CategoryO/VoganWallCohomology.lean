import BGG.CategoryO.VoganWallComplex
import BGG.CategoryO.BlockSimpleFactors
import Mathlib.LinearAlgebra.Isomorphisms

/-! The actual middle cohomology of the wall complex lies in the kernel of wall translation. -/

noncomputable section

namespace BGG.VoganWallCohomology

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO TranslationFunctors TranslationIntegralEquivalence
open Weight Weight.RationalWeylDistance Weight.RationalRootBaseTransport Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

local instance envelopingNoetherian : IsNoetherianRing U := enveloping_isNoetherianRing

section Quotients

variable {X Z : Type u} [AddCommGroup X] [Module (UniversalEnvelopingAlgebra K L) X]
  [AddCommGroup Z] [Module (UniversalEnvelopingAlgebra K L) Z]

/-- The left map of a three-term complex factors through the kernel of the right map. -/
def intoKernel (i : X →ₗ[U] Z) (p : Z →ₗ[U] X) (h : p.comp i = 0) :
    X →ₗ[U] LinearMap.ker p :=
  i.codRestrict _ (fun x => LinearMap.congr_fun h x)

/-- The ordinary middle cohomology is the kernel modulo the image of the left map. -/
abbrev Middle (i : X →ₗ[U] Z) (p : Z →ₗ[U] X) (h : p.comp i = 0) :=
  LinearMap.ker p ⧸ LinearMap.range (intoKernel i p h)

variable [Module K X] [IsScalarTower K (UniversalEnvelopingAlgebra K L) X]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K X]
  [Module K Z] [IsScalarTower K (UniversalEnvelopingAlgebra K L) Z]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K Z]

/-- The middle subquotient is again an actual object of category O. -/
theorem middle_isInCategoryO (i : X →ₗ[U] Z) (p : Z →ₗ[U] X) (h : p.comp i = 0)
    (hZ : IsInCategoryO K L H (nPos H Δ) Z) : IsInCategoryO K L H (nPos H Δ) (Middle i p h) :=
  (hZ.submodule (LinearMap.ker p)).quotient (LinearMap.range (intoKernel i p h))

/-- The multiplicity vector of a complex with exact endpoints accounts for both copies of the endpoint. -/
theorem middle_multiplicity (i : X →ₗ[U] Z) (p : Z →ₗ[U] X) (h : p.comp i = 0)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hX : IsInCategoryO K L H (nPos H Δ) X) (hZ : IsInCategoryO K L H (nPos H Δ) Z) :
    characterMultiplicity H Δ hZ = characterMultiplicity H Δ hX + characterMultiplicity H Δ hX +
      characterMultiplicity H Δ (middle_isInCategoryO H Δ i p h hZ) := by
  have e : X ≃ₗ[U] LinearMap.range (intoKernel i p h) :=
    LinearEquiv.ofInjective (intoKernel i p h) (fun x y e => hi (congrArg Subtype.val e))
  have f : (Z ⧸ LinearMap.ker p) ≃ₗ[U] X := LinearMap.quotKerEquivOfSurjective p hp
  rw [characterMultiplicity_submodule_add_quotient H Δ hZ (LinearMap.ker p),
    characterMultiplicity_submodule_add_quotient H Δ (hZ.submodule (LinearMap.ker p))
      (LinearMap.range (intoKernel i p h)),
    ProjectiveMultiplicity.characterMultiplicity_equiv H Δ
      ((hZ.submodule (LinearMap.ker p)).submodule (LinearMap.range (intoKernel i p h))) hX e.symm,
    ProjectiveMultiplicity.characterMultiplicity_equiv H Δ (hZ.quotient (LinearMap.ker p)) hX f]
  abel

end Quotients

/-- The same middle cohomology belongs to the central block of the middle term. -/
def middleObject {χ : Subalgebra.center K U →ₐ[K] K} (X Z : CentralCategory H Δ χ)
    (i : X.obj →ₗ[U] Z.obj) (p : Z.obj →ₗ[U] X.obj) (h : p.comp i = 0) :
    CentralCategory H Δ χ := by
  let hB := centralBlockProperty_submodule H Δ χ Z.obj Z.property (LinearMap.ker p)
  let Q := LinearMap.range (intoKernel i p h)
  letI : Epi (ModuleCat.ofHom Q.mkQ) := (ModuleCat.epi_iff_surjective _).mpr Q.mkQ_surjective
  exact ⟨ModuleCat.of U (Middle i p h), (centralCategoryProperty H Δ χ).prop_of_epi
    (ModuleCat.ofHom Q.mkQ) hB⟩

/-- On an integral single wall the actual middle cohomology is killed by translation to the wall. -/
theorem exists_middle_isZero_forward (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (j : Δ.support)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hj : (rationalPairing H).coroot' j (TranslationIntegralFacet.shifted H Δ mu hm) = 0)
    (hu : ∀ i : Δ.support, (rationalPairing H).coroot' i (TranslationIntegralFacet.shifted H Δ mu hm) = 0 → i = j)
    (w : W) (hw : weylLength H Δ (w * weylSimple H Δ j) < weylLength H Δ w) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let X := orbitSimple H Δ lam w
    let Z := (TranslationSingleWall.wallCrossing H Δ lam mu hl hm).obj X
    let T := translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)
    ∃ (i : X.obj →ₗ[U] Z.obj) (p : Z.obj →ₗ[U] X.obj) (h : p.comp i = 0),
      Function.Injective i ∧ Function.Surjective p ∧
        IsZero (T.obj (middleObject H Δ X Z i p h)) := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let χ := Center.centralCharacter H Δ lam
  let X := orbitSimple H Δ lam w
  let T := translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)
  let R := translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)
  letI : T.IsLeftAdjoint := (TranslationAdjunction.adjunction H Δ lam mu
    (Center.integralWeight_sub H Δ hm hl) (Center.integralWeight_sub H Δ hl hm)).isLeftAdjoint
  letI : T.IsRightAdjoint := (TranslationAdjunction.adjunction H Δ mu lam
    (Center.integralWeight_sub H Δ hl hm) (Center.integralWeight_sub H Δ hm hl)).isRightAdjoint
  let Z := R.obj (T.obj X)
  let Y := R.obj (orbitSimple H Δ mu w)
  obtain ⟨i, p, hi, hp, h⟩ := VoganWallComplex.exists_complex H Δ lam mu hd hm j hf hj hu w hw
  let C := middleObject H Δ X Z i p h
  refine ⟨i, p, h, hi, hp, ?_⟩
  change IsZero (T.obj C)
  by_contra hn
  have hid : 𝟙 (T.obj C) ≠ 0 := fun hz => hn ((IsZero.iff_id_eq_zero _).mpr hz)
  obtain ⟨v, hpos, f, hfne⟩ := BlockSimpleFactors.exists_simple_factor H Δ lam T C (T.obj C) (𝟙 _) hid
  have hv : ¬ IsZero (T.obj (orbitSimple H Δ lam v)) := fun hz => hfne (hz.eq_of_src _ _)
  let ν := Center.dotAction H Δ v.val lam
  have hpos' : 0 < characterMultiplicity H Δ C.property.1 ν := hpos
  let hZ : IsInCategoryO K L H (nPos H Δ) Z.obj := Z.property.1
  let hX : IsInCategoryO K L H (nPos H Δ) X.obj := X.property.1
  have hsum := congrArg (fun m => m ν) (middle_multiplicity H Δ i p h hi hp hX hZ)
  change characterMultiplicity H Δ hZ ν =
    characterMultiplicity H Δ hX ν + characterMultiplicity H Δ hX ν +
      characterMultiplicity H Δ C.property.1 ν at hsum
  have hwn := (TranslationSingleWall.nonzero_iff_length_decreases H Δ lam mu hd hm j hf hj hu w).mpr hw
  obtain ⟨e⟩ := TranslationWallSurvival.survives_of_bruhat_maximal H Δ _ lam mu hd hm hf w
    ((TranslationWallSurvival.nonzero_iff_bruhat_maximal H Δ _ lam mu hd hm hf w).mp hwn)
  let e' : Z ≅ Y := R.mapIso e
  have hmZY := congrArg (fun m => m ν) (ProjectiveMultiplicity.characterMultiplicity_equiv H Δ hZ Y.property.1
    ((centralCategoryInclusion H Δ χ).mapIso e').toLinearEquiv)
  by_cases hvw : v = w
  · subst v
    have hmY := TranslationWallRoundTrip.surviving_multiplicity_eq_two H Δ lam mu hd hm j hf hj hu w hw
    have hmX : characterMultiplicity H Δ hX (Center.dotAction H Δ w.val lam) = 1 := by
      rw [characterMultiplicity_simple, Finsupp.single_eq_same]
    dsimp [ν] at hsum hpos' hmZY
    change characterMultiplicity H Δ hZ (Center.dotAction H Δ w.val lam) =
      characterMultiplicity H Δ Y.property.1 (Center.dotAction H Δ w.val lam) at hmZY
    change characterMultiplicity H Δ Y.property.1 (Center.dotAction H Δ w.val lam) = 2 at hmY
    omega
  · have hnX := characterMultiplicity_nonneg H Δ hX ν
    have hpY : 0 < characterMultiplicity H Δ Y.property.1 ν := by
      change characterMultiplicity H Δ hZ ν = characterMultiplicity H Δ Y.property.1 ν at hmZY
      omega
    exact hv (TranslationWallRoundTrip.other_factor_isZero_forward H Δ lam mu hd hm j hf hj hu w v hw hvw hpY)

end BGG.VoganWallCohomology
