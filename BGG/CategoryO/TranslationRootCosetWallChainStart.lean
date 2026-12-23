import BGG.CategoryO.TranslationRootCosetWallChain
import BGG.CategoryO.TranslationRootCosetDominant

/-! The initial wall-chain state and its composition and Verma multiplicity invariants. -/

noncomputable section

namespace BGG.TranslationRootCosetSingleWall

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetUpperClosure TranslationRootCosetDominant TranslationCharacters
open TranslationVermaFiltration Verma.FiniteSimpleRationalNorm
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
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "J" => centralCategoryToO H Δ (Center.centralCharacter H Δ lam)
local notation "D" => CentralDuality.blockFunctor H Δ (Chevalley.rootAntiInvolution H Δ)
  (Chevalley.rootAntiInvolution_cartan H Δ) (Center.centralCharacter H Δ lam)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

/-- The actual antidominant Verma identifies with its irreducible quotient. -/
def antidominantVermaIso (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0<n →
    ξ ((rootSystem H).coroot a) ≠ (n:K)) :
    NativeVermaExtensions.vermaObj H Δ lam ≅ NativeVermaExtensions.simpleObj H Δ lam := by
  have h := (Verma.simple_iff_no_positive_wall H Δ lam).mpr ha
  have hQ := (Verma.maximalSubmodule_eq_bot_iff_simple H Δ lam).mpr h
  exact ObjectProperty.isoMk _ (Submodule.quotEquivOfEqBot _ hQ).symm.toModuleIso

/-- The dual Verma at the antidominant weight is also the actual irreducible quotient. -/
def antidominantDualVermaIso (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0<n →
    ξ ((rootSystem H).coroot a) ≠ (n:K)) :
    HighestWeightDuality.dualVermaObj H Δ (τ) (Chevalley.rootAntiInvolution_cartan H Δ) lam ≅
      NativeVermaExtensions.simpleObj H Δ lam := by
  let E := CategoryODuality.chevalleyEquivalence H Δ
  let e := antidominantVermaIso H Δ lam ha
  exact (E.functor.mapIso e.op).symm ≪≫
    StandardFiltrationCriterion.simpleDualIso H Δ (τ) (Chevalley.rootAntiInvolution_cartan H Δ) lam

/-- Begin the wall chain with the actual simple antidominant Verma in a shifted dominant projective Verma. -/
theorem initial_wallChain (g : G)
    (hd : Verma.ShiftedDominant H Δ (Center.dotAction H Δ g.val lam))
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0<n →
      ξ ((rootSystem H).coroot a) ≠ (n:K)) :
    Nonempty (WallChainState H Δ lam g) := by
  let ν := Center.dotAction H Δ g.val lam
  let X := sourceVerma H Δ lam g
  let Y := sourceVerma H Δ lam (1 : G)
  let w := label H Δ lam g
  let hν : Center.centralCharacter H Δ ν = χ := AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam)
  obtain ⟨e⟩ := blockVerma_iso_projective H Δ χ ν hν hd
  have hproj : Projective X := Projective.of_iso e.symm (centralProjective_projective H Δ χ ν hν)
  have hq : rootCosetOf H ν = rootCosetOf H lam := by
    have hg : g.val ∈ rootCosetStabilizer H lam := by
      rw [← rootCosetStabilizer_add_rho H Δ]
      exact g.property
    exact ((Verma.central_and_coset_eq_iff_stabilizer_dot H Δ ν lam).mpr ⟨g.val,hg,rfl⟩).2
  have hv : Center.dotAction H Δ ((1 : G).val) lam = lam := Center.dotAction_one H Δ lam
  have hEm : Verma.Embeds H Δ (Center.dotAction H Δ ((1 : G).val) lam) ν := by
    rw [hv]
    exact Verma.embeds_of_simple_of_central_and_coset H Δ ν lam ((Verma.simple_iff_no_positive_wall H Δ lam).mpr ha) hν hq
  obtain ⟨f,hf⟩ := hEm
  let j : Y ⟶ X := ObjectProperty.homMk (ModuleCat.ofHom f)
  have hj : Mono j := (centralCategory_mono_iff_injective H Δ χ j).mpr hf
  let S := orbitSimple H Δ lam (label H Δ lam (1 : G))
  let eY : Y ≅ S := by
    let μ := Center.dotAction H Δ ((1 : G).val) lam
    have hμ : Verma.maximalSubmodule H Δ μ = ⊥ := by
      rw [show μ=lam from hv]
      exact (Verma.maximalSubmodule_eq_bot_iff_simple H Δ lam).mpr ((Verma.simple_iff_no_positive_wall H Δ lam).mpr ha)
    exact ObjectProperty.isoMk _ (Submodule.quotEquivOfEqBot _ hμ).symm.toModuleIso
  let eS : (D).obj (Opposite.op S) ≅ S := (J).preimageIso
    (StandardFiltrationCriterion.simpleDualIso H Δ (τ) (Chevalley.rootAntiInvolution_cartan H Δ)
      (Center.dotAction H Δ ((1 : G).val) lam))
  refine ⟨{
    X := X
    Y := Y
    inclusion := j
    mono_inclusion := hj
    projective_X := hproj
    flag := StandardFiltration.single ν (LinearEquiv.refl U X.obj)
    Y_dual := ⟨((D).mapIso eY.op).symm ≪≫ eS ≪≫ eY.symm⟩
    labelsX := [g]
    labelsY := [1]
    character_X := sourceVerma_character H Δ lam g
    character_Y := sourceVerma_character H Δ lam 1
    sameLength := rfl
    mem_labelsX := List.mem_singleton_self _ }⟩

/-- An actual list of joint-orbit Verma characters contributes one copy per item of the antidominant simple. -/
theorem labelCharacter_antidominant_coord (B : (rationalPairing H).Base)
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0<n → ξ ((rootSystem H).coroot a) ≠ (n:K))
    (l : List G) :
    (simpleCharacterBasis H Δ).coord lam (labelCharacter H Δ lam l) = (l.length:ℤ) := by
  have h (g : G) :
      (simpleCharacterBasis H Δ).coord lam
        (vermaCharacterBasis H Δ (Center.dotAction H Δ g.val lam)) = 1 := by
    have he := sourceVerma_character H Δ lam g
    simp only [labelCharacter,List.map_singleton,List.sum_singleton] at he
    rw [← he]
    exact antidominant_multiplicity_one H Δ B lam ha g
  induction l with
  | nil => simp [labelCharacter]
  | cons g l ih =>
    change (simpleCharacterBasis H Δ).coord lam
      (vermaCharacterBasis H Δ (Center.dotAction H Δ g.val lam)+labelCharacter H Δ lam l) = _
    rw [map_add,h,ih,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]

/-- A state reaching the unit label has that actual Verma factor in its projective member. -/
theorem wallChain_flag_pos (s : WallChainState H Δ lam (1 : G)) :
    0 < s.flag.multiplicity lam := by
  let m (g : G) : ℤ := if Center.dotAction H Δ g.val lam = lam then 1 else 0
  have hc : (vermaCharacterBasis H Δ).coord lam (labelCharacter H Δ lam s.labelsX) =
      (s.labelsX.map m).sum := by
    simp only [labelCharacter,map_list_sum,List.map_map,Basis.coord_apply,Basis.repr_self,
      Finsupp.single_apply,m,Function.comp_def]
  have hnonneg (a : ℤ) (ha : a ∈ s.labelsX.map m) : 0≤a := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    unfold m
    split_ifs <;> norm_num
  have hunit : m (1 : G) ∈ s.labelsX.map m := List.mem_map.mpr ⟨1,s.mem_labelsX,rfl⟩
  have hone : m (1 : G) = 1 := by
    change (if Center.dotAction H Δ 1 lam = lam then (1:ℤ) else 0) = 1
    rw [Center.dotAction_one,if_pos rfl]
  have hsum := List.single_le_sum hnonneg _ hunit
  rw [hone] at hsum
  have hchar := congrArg ((vermaCharacterBasis H Δ).coord lam) s.character_X
  change vermaMultiplicity H Δ s.X.property.1 lam =
    (vermaCharacterBasis H Δ).coord lam (labelCharacter H Δ lam s.labelsX) at hchar
  rw [s.flag.vermaMultiplicity_eq_vector H Δ s.X.property.1,s.flag.multiplicityVector_apply,hc] at hchar
  omega

end BGG.TranslationRootCosetSingleWall

