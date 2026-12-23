import BGG.Weight.AffineRootWallUniqueness

/-! Conjugation of genuine integer affine root reflections. -/
noncomputable section
namespace BGG.RootAffine
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [P.IsCrystallographic]

/-- Conjugating an actual affine root reflection updates the root and the integer wall level. -/
theorem reflection_conjugate (a b : ι) (n m : ℤ) :
    reflection P a n * reflection P b m * reflection P a n =
      reflection P (P.reflectionPerm a b) (m - n * P.pairingIn ℤ a b) := by
  have hab : P.pairing a b = (P.pairingIn ℤ a b : K) :=
    (P.algebraMap_pairingIn ℤ a b).symm
  apply Equiv.ext
  intro x
  simp only [Equiv.Perm.mul_apply, reflection_apply, map_add, map_zsmul,
    RootPairing.reflection_reflectionPerm, LinearEquiv.mul_apply, RootPairing.root_reflectionPerm]
  rw [P.reflection_apply_root b a,hab,map_sub,map_smul,P.reflection_apply_self]
  simp only [← Int.cast_smul_eq_zsmul K,Int.cast_sub,Int.cast_mul]
  module

end BGG.RootAffine
