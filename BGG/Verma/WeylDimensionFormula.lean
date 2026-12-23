import BGG.Verma.FiniteWeylCharacter
import BGG.Weight.FiniteCharacterDifference
import BGG.Weight.WeylDimensionProduct

/-! Weyl's dimension formula and the family of dimensions k to the power
of the number of positive roots, Humphreys §2.5. -/

noncomputable section
namespace BGG.Verma.WeylDimensionFormula
open FiniteWeylCharacter BGG.Weight.WeylDimension
open LieAlgebra.IsKilling BGG.Lie.RootTriangular Module BGG.FiniteCharacter
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BGG.Verma.simpleLieRingModule BGG.Verma.simpleLieModule
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "Φ" => rootSystem H
local notation "P" => RootWords.positiveRoots (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "V" => H →ₗ[K] K
local notation "len" => RootWords.length (rootSystem H) Δ
local notation "ρ" => Center.rho H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance finiteAut : Finite (rootSystem H).Aut := Center.rootAutomorphism_finite _
local instance finiteWeyl : Fintype W := Fintype.ofFinite _

/-- Evaluation of a weight on one coroot as an additive homomorphism. -/
def corootValue (a : H.root) : V →+ K where
  toFun μ := μ ((Φ).coroot a)
  map_zero' := rfl
  map_add' _ _ := rfl

local notation "test" => moment (corootValue H) (ρ) (P)

/-- The sign in the alternant cancels the sign of the product of coroot pairings. -/
theorem moment_alternant (lam : V) :
    test (alternant H Δ lam) = (Fintype.card W : K) * shiftedProduct H Δ lam := by
  rw [alternant,map_sum]
  have hs (w : W) :
      test ((-1 : ℤ)^(len w) • exp (Center.dotAction H Δ w.val lam)) = shiftedProduct H Δ lam := by
    rw [map_zsmul,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,moment_exp]
    exact signed_shiftedProduct H Δ w lam
  simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable [IsAlgClosed K]

/-- The critical moment of the denominator is nonzero even though its
augmentation vanishes in positive rank. -/
theorem moment_denominator_ne_zero : test (denominator H Δ) ≠ 0 := by
  rw [← alternant_zero,moment_alternant]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (shiftedProduct_zero_ne_zero H Δ)

/-- The character identity after applying the full product of coroot derivatives
and then the augmentation. -/
theorem finrank_mul_shiftedProduct (lam : V) (hlam : DominantIntegral H Δ lam) :
    (finrank K (SimpleQuotient H Δ lam) : K) * shiftedProduct H Δ 0 = shiftedProduct H Δ lam := by
  obtain ⟨χ,hχ⟩ := exists_character_mul_denominator H Δ lam hlam
  have he := moment_difference_mul_basis (corootValue H) (ρ) (fun a : H.root => -(Φ).root a)
    (P) (P) rfl χ
  change test ((∑ i, exp (χ i)) * denominator H Δ) =
    (finrank K (SimpleQuotient H Δ lam) : K) * test (denominator H Δ) at he
  rw [hχ,← alternant_zero,moment_alternant,moment_alternant,mul_left_comm
    (finrank K (SimpleQuotient H Δ lam) : K)] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) he.symm

/-- Weyl's dimension formula for the simple module of a dominant integral weight. -/
theorem weyl_dimension_formula (lam : V) (hlam : DominantIntegral H Δ lam) :
    (finrank K (SimpleQuotient H Δ lam) : K) =
      (∏ a ∈ P, (lam + ρ) ((Φ).coroot a)) / (∏ a ∈ P, ρ ((Φ).coroot a)) := by
  have h := (eq_div_iff (shiftedProduct_zero_ne_zero H Δ)).mpr
    (finrank_mul_shiftedProduct H Δ lam hlam)
  simpa only [shiftedProduct,zero_add] using h

/-- On the nonnegative multiples of rho the quotient of products is a power. -/
theorem finrank_smul_rho (n : ℕ) :
    finrank K (SimpleQuotient H Δ (n • ρ)) = (n+1)^(P).card := by
  have hd : DominantIntegral H Δ (n • ρ) := by
    intro i
    exact ⟨n,by simp [Center.rho_coroot]⟩
  have hp : shiftedProduct H Δ (n • ρ) =
      (((n+1)^(P).card : ℕ) : K) * shiftedProduct H Δ 0 := by
    rw [shiftedProduct,shiftedProduct,zero_add,← succ_nsmul]
    simp only [LinearMap.smul_apply,nsmul_eq_mul,Finset.prod_mul_distrib,
      Finset.prod_const,Nat.cast_pow]
  apply Nat.cast_injective (R := K)
  exact mul_right_cancel₀ (shiftedProduct_zero_ne_zero H Δ)
    ((finrank_mul_shiftedProduct H Δ _ hd).trans hp)

/-- For every positive k there is a simple finite-dimensional module of dimension
k raised to the number of positive roots, including the rank-zero case. -/
theorem exists_simple_dimension_power (k : ℕ) (hk : 0 < k) :
    ∃ lam : V, DominantIntegral H Δ lam ∧ Module.Finite K (SimpleQuotient H Δ lam) ∧
      IsSimpleModule (UniversalEnvelopingAlgebra K L) (SimpleQuotient H Δ lam) ∧
      finrank K (SimpleQuotient H Δ lam) = k^(P).card := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hd : DominantIntegral H Δ (n • ρ) := fun i => ⟨n,by simp [Center.rho_coroot]⟩
  exact ⟨n • ρ,hd,simpleQuotient_finite_of_dominantIntegral H Δ _ hd,
    simpleQuotient_isSimple H Δ _,finrank_smul_rho H Δ n⟩

end BGG.Verma.WeylDimensionFormula
