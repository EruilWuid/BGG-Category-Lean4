import BGG.Verma.WeakBGGExteriorOne
import BGG.Verma.Irreducible

noncomputable section
namespace BGG.Verma.WeakBGGExteriorZero
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "Q" => BGG.Lie.BorelQuotient.Space H Δ
local notation "E" => WeakBGGTerms.Fiber H Δ 0
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "UB" => UniversalEnvelopingAlgebra K (bPos H Δ)
attribute [local instance] WeakBGGTerms.borelModule WeakBGGTerms.borelTower
  WeakBGGAugmentation.trivialModule WeakBGGAugmentation.trivialTower

theorem lie_zeroFiber (x : bPos H Δ) (v : E) : ⁅x,v⁆ = 0 := by
  exact ExteriorPowerAction.lie_degree_zero (R := K) x v



def termZeroEquiv : WeakBGGTerms.Term H Δ 0 ≃ₗ[U] Space H Δ 0 := by
  letI := CharacterQuotient.characterModule (borelCharacter H Δ 0)
  letI := CharacterQuotient.characterScalarTower (borelCharacter H Δ 0)
  let e := exteriorPower.zeroEquiv K Q
  let p : E →ₗ[UB] K := Induction.linearOfIota e.toLinearMap (by
    intro x v
    change e ((envelopingModule (LieModule.toEnd K (bPos H Δ) E)).smul _ v) =
      CharacterQuotient.character (borelCharacter H Δ 0) (UniversalEnvelopingAlgebra.ι K x) * e v
    rw [envelopingModule_ι_smul, CharacterQuotient.character_iota]
    change e ⁅x,v⁆ = (0 : K) * e v
    rw [lie_zeroFiber, map_zero, zero_mul])
  exact (Induction.mapEquiv (PBW.envelopingMap (bPos H Δ).incl)
    (LinearEquiv.ofBijective p e.bijective)).trans (inducedBorelEquiv H Δ 0)

def differential : WeakBGGTerms.Term H Δ 1 →ₗ[U] WeakBGGTerms.Term H Δ 0 :=
  (termZeroEquiv H Δ).symm.toLinearMap.comp (WeakBGGExteriorOne.differential H Δ)

def augmentation : WeakBGGTerms.Term H Δ 0 →ₗ[U] K :=
  (WeakBGGAugmentation.augmentation H Δ).comp (termZeroEquiv H Δ).toLinearMap

theorem exact_at_termZero : LinearMap.range (differential H Δ) = LinearMap.ker (augmentation H Δ) := by
  ext v
  change (∃ a, (termZeroEquiv H Δ).symm (WeakBGGExteriorOne.differential H Δ a) = v) ↔
    WeakBGGAugmentation.augmentation H Δ (termZeroEquiv H Δ v) = 0
  have he := SetLike.ext_iff.mp (WeakBGGExteriorOne.exact_differential H Δ) (termZeroEquiv H Δ v)
  constructor
  · rintro ⟨a, ha⟩
    exact he.mp ⟨a, (termZeroEquiv H Δ).symm_apply_eq.mp ha⟩
  · intro hv
    obtain ⟨a, ha⟩ := he.mpr hv
    exact ⟨a, (termZeroEquiv H Δ).symm_apply_eq.mpr ha⟩

theorem augmentation_surjective : Function.Surjective (augmentation H Δ) :=
  (WeakBGGAugmentation.augmentation_surjective H Δ).comp (termZeroEquiv H Δ).surjective

def trivialEquivSimple : K ≃ₗ[U] SimpleQuotient H Δ 0 := by
  letI : IsSimpleModule U K := isSimpleModule_iff_toSpanSingleton_surjective.mpr
    ⟨inferInstance, fun x hx y => ⟨algebraMap K U (y / x), by
      change (algebraMap K U (y / x)) • x = y
      rw [algebraMap_smul, smul_eq_mul, div_mul_cancel₀ _ hx]⟩⟩
  let f := WeakBGGAugmentation.augmentation H Δ
  let e := f.quotKerEquivOfSurjective (WeakBGGAugmentation.augmentation_surjective H Δ)
  have hk : IsCoatom f.ker := isSimpleModule_iff_isCoatom.mp (IsSimpleModule.congr e)
  have hker : f.ker = maximalSubmodule H Δ 0 := by
    exact (existsUnique_maximal H Δ 0).unique hk (maximalSubmodule_isCoatom H Δ 0)
  exact e.symm.trans (Submodule.quotEquivOfEq _ _ hker)

end BGG.Verma.WeakBGGExteriorZero
