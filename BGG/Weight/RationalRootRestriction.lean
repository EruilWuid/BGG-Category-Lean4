import Mathlib.LinearAlgebra.RootSystem.BaseChange
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.LinearAlgebra.RootSystem.Basic
import Mathlib.Tactic

/-! Actual crystallographic and reduced structures on rationally restricted root systems. -/
noncomputable section
namespace BGG.Weight.RationalRestriction
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [Module ℚ M] [IsScalarTower ℚ K M]
  [AddCommGroup N] [Module K N] [Module ℚ N] [IsScalarTower ℚ K N]
  (P : RootPairing ι K M N) [P.IsRootSystem] [P.IsCrystallographic]
local instance restrictedPairingValued : P.IsValuedIn ℚ := RootPairing.IsValuedIn.trans P ℚ ℤ
local notation "PQ" => P.restrictScalars ℚ

/-- Coxeter weights of the actual rational restriction retain their original values. -/
theorem restriction_coxeterWeight_cast (i j : ι) :
    algebraMap ℚ K ((PQ).coxeterWeight i j) = P.coxeterWeight i j := by
  simp only [RootPairing.coxeterWeight,map_mul,P.restrictScalars_pairing]

/-- Original integral Cartan entries provide actual integer witnesses in the rational system. -/
instance restriction_isCrystallographic : (PQ).IsCrystallographic where
  exists_value i j := by
    obtain ⟨n,hn⟩ := P.exists_value (S:=ℤ) i j
    refine ⟨n,?_⟩
    apply FaithfulSMul.algebraMap_injective ℚ K
    rw [P.restrictScalars_pairing]
    simpa using hn

/-- Finite reduced root systems remain reduced on the actual rational root spans. -/
instance restriction_isReduced [Finite ι] [P.IsReduced] : (PQ).IsReduced where
  eq_or_eq_neg i j h := by
    have hq : (PQ).coxeterWeight i j = 4 :=
      ((PQ).coxeterWeight_eq_four_iff_not_linearIndependent).mpr h
    have hk : P.coxeterWeight i j = 4 := by
      have he := congrArg (algebraMap ℚ K) hq
      rw [restriction_coxeterWeight_cast P] at he
      simpa using he
    have hdep : ¬ LinearIndependent K ![P.root i,P.root j] :=
      (P.coxeterWeight_eq_four_iff_not_linearIndependent).mp hk
    rcases RootPairing.IsReduced.eq_or_eq_neg (P:=P) i j hdep with he | he
    · left; exact Subtype.ext he
    · right; exact Subtype.ext he

/-- The chosen integer Cartan entries agree before and after rational restriction. -/
theorem restriction_pairingIn_int (i j : ι) :
    (PQ).pairingIn ℤ i j = P.pairingIn ℤ i j := by
  apply Int.cast_injective (α:=K)
  have hq := (PQ).algebraMap_pairingIn ℤ i j
  have hq' := congrArg (algebraMap ℚ K) hq
  rw [P.restrictScalars_pairing] at hq'
  have hk := P.algebraMap_pairingIn ℤ i j
  simpa using hq'.trans hk.symm

end BGG.Weight.RationalRestriction
