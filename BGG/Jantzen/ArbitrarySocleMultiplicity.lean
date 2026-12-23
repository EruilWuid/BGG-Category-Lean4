import BGG.Jantzen.LastIndexCount
import BGG.CategoryO.TranslationRootCosetAntidominantFlag
import BGG.Weight.IntegralDotOrbit
import BGG.Verma.SimplicityCriterion

/-! The multiplicity-one input for the last Jantzen index in arbitrary blocks (§§5.3, 7.16). -/
set_option Elab.async false
noncomputable section
namespace BGG.Jantzen.Deformation
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
open Weight Verma.FiniteSimpleRationalNorm
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
local notation "ρ" => Center.rho H Δ
local notation "Φ" => rootSystem H
local notation "J" => reducedFiltration H Δ

local instance arbSocleNoetherian : IsNoetherianRing U := enveloping_isNoetherianRing

theorem multiplicity_one_in_orbit (lam μ : Wt)
    (ha : ShiftedAntidominant H Δ lam) (ho : μ ∈ integralDotOrbit H Δ lam) :
    characterMultiplicity H Δ (Verma.isInCategoryO H Δ μ) lam = 1 := by
  obtain ⟨g,hg,rfl⟩ := ho
  let w : rootCosetStabilizer H (lam+ρ) :=
    ⟨g,by rw [rootCosetStabilizer_add_rho]; exact hg⟩
  let B : (rationalPairing H).Base := RationalRootBaseTransport.base (Φ) Δ
  exact TranslationRootCosetSingleWall.antidominant_multiplicity_one H Δ B lam ha w

/-- An actual copy of the antidominant simple is contained in every
nonzero submodule and occurs only once in the ambient Verma. -/
theorem essential_socle_multiplicity_one (μ : Wt) :
    ∃ (ν : Wt) (i : Verma.SimpleQuotient H Δ ν →ₗ[U] Verma.Space H Δ μ),
      ν ∈ integralDotOrbit H Δ μ ∧ ShiftedAntidominant H Δ ν ∧ Function.Injective i ∧
      (∀ Q : Submodule U (Verma.Space H Δ μ), Q ≠ ⊥ → i.range ≤ Q) ∧
      characterMultiplicity H Δ (Verma.isInCategoryO H Δ μ) ν = 1 := by
  obtain ⟨ν,⟨hν,ha⟩,_⟩ := unique_antidominant H Δ μ
  have ho : μ ∈ integralDotOrbit H Δ ν := by
    rw [orbit_eq_of_mem H Δ μ ν hν]
    exact self_in_orbit H Δ μ
  obtain ⟨g,hg,he⟩ := ho
  have hh := (Verma.central_and_coset_eq_iff_stabilizer_dot H Δ μ ν).mpr ⟨g,hg,he⟩
  let hs := (Verma.simple_iff_no_positive_wall H Δ ν).mpr ha
  obtain ⟨j,hj⟩ := Verma.embeds_of_simple_of_central_and_coset H Δ μ ν hs hh.1 hh.2
  let d := Submodule.quotEquivOfEqBot (Verma.maximalSubmodule H Δ ν)
    ((Verma.maximalSubmodule_eq_bot_iff_simple H Δ ν).mpr hs)
  let i : Verma.SimpleQuotient H Δ ν →ₗ[U] Verma.Space H Δ μ := j.comp d.toLinearMap
  have hi : Function.Injective i := hj.comp d.injective
  let := Verma.simpleQuotient_isSimple H Δ ν
  have hat : IsAtom i.range :=
    isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr (LinearEquiv.ofInjective i hi).symm)
  refine ⟨ν,i,hν,ha,hi,?_,multiplicity_one_in_orbit H Δ ν μ ha ⟨g,hg,he⟩⟩
  intro Q hQ
  have hle := (hat.le_iff_eq (Verma.submodule_inf_ne_bot H Δ μ i.range Q hat.ne_bot hQ)).mp inf_le_left
  exact hle.ge.trans inf_le_right

/-- No regularity, integrality or multiplicity hypothesis is imposed on μ. -/
theorem arbitrary_last_index (μ : Wt) (n : ℕ) (hn : J μ n ≠ ⊥) (ht : J μ (n+1) = ⊥) :
    n = Fintype.card (PositiveWall H Δ μ) := by
  obtain ⟨ν,i,_,_,hi,hess,hm⟩ := essential_socle_multiplicity_one H Δ μ
  exact last_index_eq_card_positiveWall_of_detector H Δ μ ν
    (submodule_multiplicity_one_of_essential H Δ μ ν i hi hess hm) n hn ht

end BGG.Jantzen.Deformation
