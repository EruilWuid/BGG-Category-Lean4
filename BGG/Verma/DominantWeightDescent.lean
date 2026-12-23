import BGG.Verma.FiniteSimpleRationalNorm
import BGG.Weight.RationalRootBaseTransport

/-! Lowering a weight toward a specified dominant integral weight (§2.7). -/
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

/-- A nonzero positive displacement above a dominant target has a
support index where the current weight has positive coroot coordinate. -/
theorem exists_lowering_index (μ ν : Wt) (hμ : DominantIntegral H Δ μ) (hν : intWt ν)
    (c : Δ.support →₀ ℕ) (hc : ν-μ = comb c) (hne : ν ≠ μ) :
    ∃ i : Δ.support, 0 < c i ∧ ∃ n : ℕ, 0 < n ∧ ν ((generatorBasis H Δ).h' i) = (n : K) := by
  let x := ratWt μ (Center.integralWeight_of_dominantIntegral H Δ hμ)
  let y := ratWt ν hν
  let A := form (Q) (B)
  have he : y-x = ∑ i : Δ.support, c i • (Q).root i := by
    apply Subtype.ext
    change ν-μ = _
    rw [hc,positiveCombination_eq_finite_sum]
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Nat.cast_smul_eq_nsmul]
    rfl
  have hneq : y ≠ x := fun h => hne (congrArg Subtype.val h)
  have hpos : 0 < A (y-x) (y-x) := form_pos (Q) (B) (sub_ne_zero.mpr hneq)
  have hlo : 0 ≤ A x (y-x) := by
    rw [he,map_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [map_nsmul]
    exact nsmul_nonneg (pairing_nonneg_simple H Δ (B) μ hμ i) _
  have hsum : 0 < A y (y-x) := by
    rw [map_sub A y x,LinearMap.sub_apply] at hpos
    exact lt_of_le_of_lt hlo (sub_pos.mp hpos)
  rw [he,map_sum] at hsum
  obtain ⟨i,hi⟩ : ∃ i : Δ.support, 0 < A y (c i • (Q).root i) := by
    by_contra! hn
    exact hsum.not_ge (Finset.sum_nonpos fun j _ => hn j)
  rw [map_nsmul,nsmul_eq_mul] at hi
  have hci : 0 < c i := Nat.pos_of_ne_zero (by intro h; simp [h] at hi)
  have hp := (form_root_pos_iff (Q) (B) i y).mp
    (pos_of_mul_pos_right hi (Nat.cast_nonneg _))
  obtain ⟨z,hz⟩ := hν i
  have hcor : (Φ).coroot i = (generatorBasis H Δ).h' i :=
    (Subtype.ext (generatorBasis_h H Δ i)).symm
  have hq : (Q).coroot' i y = (z : ℚ) := by
    apply FaithfulSMul.algebraMap_injective ℚ K
    rw [cast_coroot,hcor,map_intCast]
    exact hz
  rw [hq] at hp
  have hzpos : 0 < z := by exact_mod_cast hp
  refine ⟨i,hci,z.toNat,by omega,hz.trans ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg hzpos.le).symm

/-- An assertion preserved by one lowering at a positive simple coroot
propagates from an integral weight to each dominant weight below it. -/
theorem descent (S : Wt → Prop)
    (hstep : ∀ ν : Wt, intWt ν → S ν → ∀ i : Δ.support, ∀ n : ℕ, 0 < n →
      ν ((generatorBasis H Δ).h' i) = (n : K) → S (ν-(Φ).root i))
    (μ : Wt) (hμ : DominantIntegral H Δ μ)
    (ν : Wt) (hν : intWt ν) (hle : LEw μ ν) (hS : S ν) : S μ := by
  obtain ⟨c,hc⟩ := hle
  induction hsize : (∑ i : Δ.support, c i) using Nat.strong_induction_on generalizing c ν with
  | h k ih =>
    by_cases he : ν = μ
    · exact he ▸ hS
    obtain ⟨i,hi,n,hn,hval⟩ := exists_lowering_index H Δ μ ν hμ hν c hc he
    let d := c - Finsupp.single i 1
    have hle' : Finsupp.single i 1 ≤ c := by
      intro j
      by_cases hj : i = j
      · subst j; simpa using Nat.succ_le_of_lt hi
      · simp [hj]
    have hd : d + Finsupp.single i 1 = c := tsub_add_cancel_of_le hle'
    have hlt : (∑ j : Δ.support, d j) < k := by
      rw [← hsize,← hd]
      simp [Finsupp.add_apply,Finset.sum_add_distrib,Finsupp.single_apply]
    have hint : intWt (ν-(Φ).root i) := by
      apply Center.integralWeight_of_weightLE H Δ hν
      exact ⟨Finsupp.single i 1,by simp⟩
    have hd' : ν - (Φ).root i - μ = comb d := by
      rw [← hd,map_add,positiveCombination_single,Nat.cast_one,one_smul] at hc
      rw [sub_right_comm,hc,add_sub_cancel_right]
    exact ih _ hlt _ hint (hstep ν hν hS i n hn hval) d hd' rfl

end BGG.Verma.WeightDiagram
