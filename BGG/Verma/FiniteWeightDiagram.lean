import BGG.Verma.DominantWeightDescent
import BGG.Weight.RestrictedDualStable
import BGG.Weight.FiniteReflection

/-! The dominant-weight and Weyl-orbit description of the weight diagram (§2.7). -/
noncomputable section
namespace BGG.Verma.WeightDiagram
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open BGG.Weight.RationalWeylInvariantForm BGG.Verma.FiniteSimpleRationalNorm
open scoped Classical
attribute [local instance] BGG.Verma.FiniteSimpleRationalNorm.weightRat
  BGG.Verma.FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "Φ" => rootSystem H
local notation "Q" => rationalPairing H
local notation "B" => RationalRootBaseTransport.base (rootSystem H) Δ
local notation "Wt" => H →ₗ[K] K
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "roots" => fun i : Δ.support => RootPairing.root (rootSystem H) i
local notation "comb" => positiveCombination (k := K) (roots)
local notation "LEw" => WeightLE (k := K) (roots)
local notation "intWt" => Center.IntegralWeight H Δ
local notation "ratWt" => rationalWeight H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open LieModule
attribute [local instance] simpleLieRingModule simpleLieModule
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A positive simple coroot coordinate guarantees that lowering along that
simple root does not annihilate any nonzero weight vector. -/
theorem lower_nonzero {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [Module.Finite K M] (ν : Wt) {v : M} (hv : v ≠ 0)
    (hw : v ∈ weightSpace M ν) (i : Δ.support) (n : ℕ) (hn : 0 < n)
    (he : ν ((generatorBasis H Δ).h' i) = (n : K)) : ⁅(generatorBasis H Δ).f i,v⁆ ≠ 0 := by
  let b := generatorBasis H Δ
  intro hz
  have hh : ⁅b.h i,v⁆ = ν (b.h' i) • v := (mem_weightSpace ν v).mp hw (b.h' i)
  have hp : (b.sl2 i).symm.HasPrimitiveVectorWith v (-(n : K)) :=
    { ne_zero := hv
      lie_h := by rw [neg_lie,hh,he,neg_smul]
      lie_e := hz }
  obtain ⟨k,hk⟩ := hp.exists_nat
  have hcast : ((n+k : ℕ) : K) = 0 := by rw [Nat.cast_add,← hk,add_neg_cancel]
  have := Nat.cast_injective (R := K) (hcast.trans Nat.cast_zero.symm)
  omega

/-- The weight diagram of a finite module is closed under a simple lowering
whenever the current coroot value is positive. -/
theorem weight_lower {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [Module.Finite K M] (ν : Wt)
    (hv : weightCharacter (M := M) ν ≠ 0) (i : Δ.support) (n : ℕ) (hn : 0 < n)
    (he : ν ((generatorBasis H Δ).h' i) = (n : K)) :
    weightCharacter (M := M) (ν-(Φ).root i) ≠ 0 := by
  obtain ⟨v,hv₀⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank K (weightSpace M ν) from Nat.pos_of_ne_zero hv)
  let b := generatorBasis H Δ
  have hnz := lower_nonzero H Δ ν (v := v.val)
    (fun h => hv₀ (Subtype.ext h)) v.property i n hn he
  have hf : b.f i ∈ weightSpace L (-b.baseSupp i) := by
    apply (mem_weightSpace _ _).mpr
    intro h
    change ⁅h,b.f i⁆ = (-b.baseSupp i) h • b.f i
    simpa only [LinearMap.neg_apply,neg_smul,neg_neg] using
      congrArg Neg.neg (b.baseSupp_apply_smul_f i h).symm
  have hmem : ⁅b.f i,v.val⁆ ∈ weightSpace M (ν-(Φ).root i) := by
    rw [← generatorBasis_baseSupp H Δ i,sub_eq_add_neg,add_comm]
    exact lie_mem_weightSpace_add H _ _ hf v.property
  exact Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨_,hmem⟩,fun h => hnz (congrArg Subtype.val h)⟩)

/-- Every dominant integral weight below the highest weight occurs in the simple module. -/
theorem dominant_occurs (lam μ : Wt) (hl : DominantIntegral H Δ lam)
    (hμ : DominantIntegral H Δ μ) (hle : LEw μ lam) :
    weightCharacter (M := SimpleQuotient H Δ lam) μ ≠ 0 := by
  let := simpleQuotient_finite_of_dominantIntegral H Δ lam hl
  refine descent H Δ (fun ν => weightCharacter (M := SimpleQuotient H Δ lam) ν ≠ 0)
    (fun ν _ h => weight_lower H Δ ν h) μ hμ lam
    (Center.integralWeight_of_dominantIntegral H Δ hl) hle ?_
  rw [simple_character_highest]
  exact one_ne_zero

/-- The full weight diagram consists of the Weyl orbits of the dominant
integral weights below the given highest weight. -/
theorem occurs_iff_dominant_orbit [IsAlgClosed K] (lam μ : Wt) (hl : DominantIntegral H Δ lam) :
    weightCharacter (M := SimpleQuotient H Δ lam) μ ≠ 0 ↔
      ∃ w : W, DominantIntegral H Δ (w • μ) ∧ LEw (w • μ) lam := by
  let := simpleQuotient_finite_of_dominantIntegral H Δ lam hl
  have hlow (ν : Wt) (hv : weightCharacter (M := SimpleQuotient H Δ lam) ν ≠ 0) :
      LEw ν lam := by
    by_contra hn
    exact hv (simple_character_eq_zero_of_not_le H Δ lam ν hn)
  constructor
  · intro hv
    have hi := Center.integralWeight_of_weightLE H Δ
      (Center.integralWeight_of_dominantIntegral H Δ hl) (hlow μ hv)
    obtain ⟨g,hg⟩ := Center.exists_dominantIntegral_in_weyl_orbit H Δ hi
    let w : W := ⟨g.val,Center.simpleReflectionGroup_le_weylGroup H Δ g.property⟩
    refine ⟨w,hg,hlow _ ?_⟩
    rwa [WeightReflection.weightCharacter_weyl]
  · rintro ⟨w,hd,hle⟩
    have h := dominant_occurs H Δ lam (w • μ) hl hd hle
    rwa [WeightReflection.weightCharacter_weyl] at h

end BGG.Verma.WeightDiagram
