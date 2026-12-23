import BGG.Verma.FiniteWeylCharacter
import BGG.Weight.DominantDotBruhat
import BGG.Center.DominantShift

/-! Stabilization of the weights a fixed distance below n rho (§2.4). -/
noncomputable section
namespace BGG.Verma.KostantStabilization
open BGG.Weight FiniteWeylCharacter WeylCharacterIdentity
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

attribute [local instance] FiniteWeylCharacter.finiteAut FiniteWeylCharacter.finiteWeyl
  FiniteWeylCharacter.convolutionRing
local notation "α" => fun i : Δ.support => RootPairing.root (rootSystem H) i
local notation "comb" => positiveCombination (k := K) (α)

variable [IsAlgClosed K]

/-- Kostant's multiplicity formula indexed by individual Weyl elements. -/
theorem kostant_sum (lam : V) (hlam : DominantIntegral H Δ lam) (μ : V) :
    simpleFormalCharacter H Δ lam μ =
      ∑ w : W, (-1 : ℤ)^(len w) * partitionCharacter H Δ (μ - Center.dotAction H Δ w.val lam) := by
  let f := (coefficient H Δ μ).comp (AddMonoidHom.mulLeft (partitionElement H Δ))
  have he : simpleFormalCharacter H Δ lam μ = f (numerator H Δ lam) :=
    congrArg (fun c => coefficient H Δ μ c) (partition_mul_numerator H Δ lam hlam).symm
  rw [he,← toFormal_alternant,alternant,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [map_zsmul,toFormal_exp,map_zsmul,zsmul_eq_mul]
  exact congrArg (fun z : ℤ => (-1 : ℤ)^(len w) * z)
    (FormalCharacter.mul_exponential_apply (partitionElement H Δ)
      (Center.dotAction H Δ w.val lam) μ)

omit [IsAlgClosed K] in
/-- No other dot-orbit term can reach a weight whose every simple-root
deficit is at most n. -/
theorem not_le_other_dot (n : ℕ) (c : Δ.support →₀ ℕ) (hc : ∀ i, c i ≤ n)
    (w : W) (hw : w ≠ 1) :
    ¬ WeightLE (k := K) (α) (n • ρ - comb c) (Center.dotAction H Δ w.val (n • ρ)) := by
  let s : Center.simpleReflectionGroup H Δ := ⟨w.val,by
    rw [Center.simpleReflectionGroup_eq_weylGroup]; exact w.property⟩
  obtain ⟨d,hd⟩ := Center.dominantIntegral_weylBounded H Δ _ (Center.rho_dominantIntegral H Δ) s
  change ρ - w.val.weightEquiv (ρ) = comb d at hd
  rintro ⟨b,hb⟩
  have he : c = b + (n+1) • d := by
    apply positiveCombination_injective (k := K) («α» := (α)) Δ.linearIndepOn_root
    rw [map_add,map_nsmul,← hb,← hd,Center.dotAction,smul_sub,← succ_nsmul,map_nsmul]
    simp only [succ_nsmul]
    abel
  have hd₀ : d = 0 := by
    ext i
    have hi := DFunLike.congr_fun he i
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hi
    change d i = 0
    by_contra hn
    have hle : n+1 ≤ (n+1)*d i := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)
    have := hc i
    omega
  rw [hd₀,map_zero,sub_eq_zero] at hd
  apply hw
  have hz : DominantIntegral H Δ 0 := fun _ => ⟨0,by simp⟩
  apply dominant_weylDot_injective H Δ hz
  change Center.dotAction H Δ w.val 0 = Center.dotAction H Δ 1 0
  rw [Center.dotAction_one,Center.dotAction,zero_add,← hd,sub_self]

/-- Explicit stable range in the simple-root coordinates of the deficit. -/
theorem multiplicity_eq_partition (n : ℕ) (c : Δ.support →₀ ℕ) (hc : ∀ i, c i ≤ n) :
    weightCharacter (M := SimpleQuotient H Δ (n • ρ)) (n • ρ - comb c) = negativePartition H Δ (-(comb c)) := by
  have h := kostant_sum H Δ (n • ρ) (Center.nsmul_rho_dominantIntegral H Δ n) (n • ρ - comb c)
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)] at h
  · have hlen : len 1 = 0 := by rw [← weylLength_eq_rootWords_length,weylLength_one]
    have hd : n • ρ - comb c - Center.dotAction H Δ (1 : W).val (n • ρ) = -(comb c) := by
      change n • ρ - comb c - Center.dotAction H Δ 1 (n • ρ) = _
      rw [Center.dotAction_one]
      abel
    rw [hlen,pow_zero,one_mul,hd] at h
    exact Int.ofNat_inj.mp h
  · intro w _ hw
    rw [← formalCharacter_translation,formalCharacter,
      character_eq_zero_of_not_le H Δ _ _ (not_le_other_dot H Δ n c hc w hw),Nat.cast_zero,mul_zero]

/-- Every fixed positive-cone deficit stabilizes to Kostant's partition number. -/
theorem eventually_multiplicity_eq_partition (ν : V) (hν : WeightLE (k := K) (α) 0 ν) :
    ∃ N : ℕ, ∀ n ≥ N, weightCharacter (M := SimpleQuotient H Δ (n • ρ)) (n • ρ - ν) = negativePartition H Δ (-ν) := by
  obtain ⟨c,hc⟩ := hν
  rw [sub_zero] at hc
  subst ν
  refine ⟨Finset.univ.sup (fun i => c i),fun n hn => multiplicity_eq_partition H Δ n c ?_⟩
  exact fun i => (Finset.le_sup (f := fun j => c j) (Finset.mem_univ i)).trans hn

end BGG.Verma.KostantStabilization
