import BGG.Verma.BGGCharacterEuler
import BGG.CategoryO.CharacterExpansion
import BGG.Verma.WeakBGGExteriorZero
import BGG.Verma.PartitionDenominator

/-! The Weyl character identity inside the bounded convolution ring. -/
noncomputable section
namespace BGG.Verma.WeylCharacterIdentity
open LieAlgebra.IsKilling BGG.Lie.RootTriangular Module
open scoped Classical BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] WeakBGGAugmentation.trivialModule WeakBGGAugmentation.trivialTower
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "m" => RootWords.length (rootSystem H) Δ (RootWords.longest (rootSystem H) Δ)
local instance convolutionRing : CommRing (FormalCharacter (K := K) (fun i : Δ.support => (rootSystem H).root i)) := Verma.characterRing H Δ
local instance trivialComm : SMulCommClass (UniversalEnvelopingAlgebra K L) K K :=
  ⟨fun a k x => mul_left_comm _ k x⟩

def coefficient (μ : H →ₗ[K] K) : (FormalCharacter (K := K) (fun i : Δ.support => (rootSystem H).root i)) →+ ℤ where
  toFun f := f.val μ
  map_zero' := rfl
  map_add' _ _ := rfl

def numerator (lam : H →ₗ[K] K) : (FormalCharacter (K := K) (fun i : Δ.support => (rootSystem H).root i)) := by
  letI (n : ℕ) := Fintype.ofFinite (WeakBGGCanonicalBiproduct.Layer H Δ n)
  exact ∑ n ∈ Finset.range (m+1), (-1 : ℤ)^n •
    ∑ w : WeakBGGCanonicalBiproduct.Layer H Δ n,
      FormalCharacter.exponential (Center.dotAction H Δ w.val.val lam)

def simpleCharacter (lam : H →ₗ[K] K) : (FormalCharacter (K := K) (fun i : Δ.support => (rootSystem H).root i)) :=
  ⟨BGG.formalCharacter H (SimpleQuotient H Δ lam), simpleFormalCharacter_boundedSupport H Δ lam⟩

theorem partition_mul_numerator (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam) :
    partitionElement H Δ * numerator H Δ lam = simpleCharacter H Δ lam := by
  letI (n : ℕ) := Fintype.ofFinite (WeakBGGCanonicalBiproduct.Layer H Δ n)
  apply Subtype.ext
  funext μ
  change coefficient H Δ μ (partitionElement H Δ * numerator H Δ lam) =
    BGG.formalCharacter H (SimpleQuotient H Δ lam) μ
  rw [numerator,Finset.mul_sum,map_sum]
  refine Eq.trans ?_ (BGGCharacterEuler.kostant_weight H Δ lam hlam μ).symm
  apply Finset.sum_congr rfl
  intro n _
  let evalProduct := (coefficient H Δ μ).comp (AddMonoidHom.mulLeft (partitionElement H Δ))
  change evalProduct ((-1 : ℤ)^n • ∑ w : WeakBGGCanonicalBiproduct.Layer H Δ n,
      FormalCharacter.exponential (Center.dotAction H Δ w.val.val lam)) = _
  rw [map_zsmul,map_sum,zsmul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  exact FormalCharacter.mul_exponential_apply (partitionElement H Δ)
    (Center.dotAction H Δ w.val.val lam) μ

theorem trivial_character : BGG.formalCharacter H K = weightDelta (0 : H →ₗ[K] K) := by
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := K)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := K)
  have hact (h : H) (x : K) : ⁅h,x⁆ = 0 := by
    change (Center.augmentation : UniversalEnvelopingAlgebra K L →ₐ[K] K)
      (UniversalEnvelopingAlgebra.ι K (h:L)) * x = 0
    rw [Center.augmentation_iota,zero_mul]
  funext μ
  change (finrank K (LieModule.weightSpace K μ) : ℤ) = weightDelta _ μ
  by_cases hμ : μ = 0
  · subst μ
    have he : (LieModule.weightSpace K (0 : H →ₗ[K] K)).toSubmodule = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      exact (LieModule.mem_weightSpace _ _).mpr (fun h => by rw [hact,LinearMap.zero_apply,zero_smul])
    change (finrank K (LieModule.weightSpace K (0 : H →ₗ[K] K)).toSubmodule : ℤ) = _
    rw [he,finrank_top,finrank_self,weightDelta_self]
    rfl
  · have he : (LieModule.weightSpace K μ).toSubmodule = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      change x = 0
      by_contra hnx
      apply hμ
      ext h
      have hh := (LieModule.mem_weightSpace _ _).mp hx h
      rw [hact,smul_eq_mul] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_right hnx
    change (finrank K (LieModule.weightSpace K μ).toSubmodule : ℤ) = _
    rw [he,finrank_bot]
    simp [weightDelta,hμ]

theorem partition_mul_denominator : partitionElement H Δ * numerator H Δ 0 = 1 := by
  have h₀ : DominantIntegral H Δ 0 := fun i => ⟨0,by simp⟩
  rw [partition_mul_numerator H Δ 0 h₀]
  apply Subtype.ext
  exact (formalCharacter_eq_of_equiv (H := H) (WeakBGGExteriorZero.trivialEquivSimple H Δ)).symm.trans
    (trivial_character H)

/-- The Weyl character identity with the alternating weight sum for the denominator. -/
theorem character_mul_denominator (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam) :
    simpleCharacter H Δ lam * numerator H Δ 0 = numerator H Δ lam := by
  rw [← partition_mul_numerator H Δ lam hlam]
  calc
    _ = (partitionElement H Δ * numerator H Δ 0) * numerator H Δ lam := by ac_rfl
    _ = _ := by rw [partition_mul_denominator,one_mul]

/-- The alternating denominator equals the product over the actual positive roots. -/
theorem numerator_zero_eq_root_product :
    numerator H Δ 0 = PartitionDenominator.denominator H Δ := by
  calc
    _ = (partitionElement H Δ * PartitionDenominator.denominator H Δ) * numerator H Δ 0 := by
      rw [PartitionDenominator.partition_mul_denominator,one_mul]
    _ = (partitionElement H Δ * numerator H Δ 0) * PartitionDenominator.denominator H Δ := by
      ac_rfl
    _ = _ := by rw [partition_mul_denominator,one_mul]

theorem character_mul_root_product (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam) :
    simpleCharacter H Δ lam * PartitionDenominator.denominator H Δ = numerator H Δ lam := by
  rw [← numerator_zero_eq_root_product]
  exact character_mul_denominator H Δ lam hlam

end BGG.Verma.WeylCharacterIdentity
