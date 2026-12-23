import BGG.CategoryO.JointBasisTranslation

/-! The Verma expansion of a simple character uses just the distinct
weights in its joint block. All coefficients are the actual coordinates
in the character lattice. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationBlockClasses
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetBlock JointFamilies
open TranslationVermaFiltration
open Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "χ" => Center.centralCharacter H Δ
local notation "B₀" => RationalRootBaseTransport.base (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "dot" => Center.dotAction H Δ
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
local notation "B" => TranslationRootCosetBlock.Block H Δ
local notation "propB" => TranslationRootCosetBlock.property H Δ
local notation "J" => centralCategoryToO H Δ
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
local notation "S" => TranslationIntegralEquivalence.orbitSimple H Δ


variable (lam : H →ₗ[K] K)
local notation "Iλ" => Labels H Δ lam
local notation "ch" => GrothendieckGroup.characterEquiv H Δ
local notation "j" => classInclusion H Δ lam

def representativeAt (x : Iλ) : W := ((label_iff H Δ lam x.val).mp x.property).choose

theorem representativeAt_eq (x : Iλ) : dot (representativeAt H Δ lam x).val lam = x.val :=
  ((label_iff H Δ lam x.val).mp x.property).choose_spec.2

theorem representativeAt_mem (x : Iλ) :
    (representativeAt H Δ lam x).val ∈ rootCosetStabilizer H (lam+ρ) :=
  ((label_iff H Δ lam x.val).mp x.property).choose_spec.1

instance labelsFinite : Finite (Iλ) := by
  let := Center.rootAutomorphism_finite (rootSystem H)
  apply Finite.of_injective (representativeAt H Δ lam)
  intro x y he
  apply Subtype.ext
  rw [← representativeAt_eq H Δ lam x,← representativeAt_eq H Δ lam y,he]

instance labelsFintype : Fintype (Iλ) := Fintype.ofFinite _

theorem character_simple (x : Iλ) :
    ch (j (simpleBasis H Δ lam x)) = simpleCharacterBasis H Δ x.val := by
  rw [simpleBasis,projectedBasis_apply,GrothendieckGroup.simpleBasis_apply,
    GrothendieckGroup.characterEquiv_classOf,CharacterObject.character_simple]

theorem character_verma (x : Iλ) :
    ch (j (vermaBasis H Δ lam x)) = vermaCharacterBasis H Δ x.val := by
  rw [vermaBasis,projectedBasis_apply,GrothendieckGroup.vermaBasis_apply,
    GrothendieckGroup.characterEquiv_classOf,CharacterObject.character_verma]

def coefficient (x y : Iλ) : ℤ :=
  (vermaCharacterBasis H Δ).repr (simpleCharacterBasis H Δ x.val) y.val

theorem expansion_in_characters (x : Iλ) :
    simpleCharacterBasis H Δ x.val =
      ∑ y : Iλ, ((vermaBasis H Δ lam).repr (simpleBasis H Δ lam x) y) •
        vermaCharacterBasis H Δ y.val := by
  have he := congrArg (fun t => ch (j t)) ((vermaBasis H Δ lam).sum_repr (simpleBasis H Δ lam x))
  simp only [map_sum,map_zsmul,character_simple,character_verma] at he
  exact he.symm

theorem coefficient_eq (x y : Iλ) :
    coefficient H Δ lam x y = (vermaBasis H Δ lam).repr (simpleBasis H Δ lam x) y := by
  unfold coefficient
  rw [expansion_in_characters H Δ lam x]
  change (vermaCharacterBasis H Δ).coord y.val _ = _
  rw [map_sum,Finset.sum_eq_single y]
  · rw [map_zsmul,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same]
    simp
  · intro z _ hz
    have hn : y.val ≠ z.val := fun e => hz (Subtype.ext e.symm)
    rw [map_zsmul,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_of_ne hn,smul_zero]
  · simp

theorem expansion (x : Iλ) :
    simpleBasis H Δ lam x = ∑ y : Iλ, coefficient H Δ lam x y • vermaBasis H Δ lam y := by
  simp only [coefficient_eq,Basis.sum_repr]

theorem coefficient_outside (x : Iλ) (ν : Wt)
    (hν : label H Δ ν ≠ label H Δ lam) :
    (vermaCharacterBasis H Δ).repr (simpleCharacterBasis H Δ x.val) ν = 0 := by
  rw [expansion_in_characters H Δ lam x]
  change (vermaCharacterBasis H Δ).coord ν _ = _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro y _
  have hn : ν ≠ y.val := fun e => hν (e.symm ▸ y.property)
  rw [map_zsmul,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_of_ne hn,smul_zero]

end BGG.TranslationBlockClasses
