import BGG.Weight.RootPairingAffine

/-! Actual integer affine root walls and their transformation under affine reflections. -/
noncomputable section
namespace BGG.RootAffine
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [P.IsCrystallographic]

/-- The genuine affine wall with integer coroot coordinate. -/
def affineRootWall (a : ι) (z : ℤ) : Set (M) :=
  {x | P.coroot' a x = (z : K)}

/-- The exact affine action on a coroot coordinate, with its integral Cartan correction. -/
theorem affineRootReflection_coroot (a b : ι) (n : ℤ) (x : M) :
    P.coroot' b (reflection P a n x) =
      P.coroot' (P.reflectionPerm a b) x +
        ((n * P.pairingIn ℤ a b : ℤ) : K) := by
  rw [reflection_apply, map_add, map_zsmul, RootPairing.coroot'_reflection]
  congr 1
  rw [Int.cast_mul, zsmul_eq_mul]
  congr 1
  exact (P.algebraMap_pairingIn ℤ a b).symm

/-- The inverse image of an integer affine root wall is another actual integer root wall. -/
theorem affineRootReflection_mem_wall_iff (a b : ι) (n m : ℤ) (x : M) :
    reflection P a n x ∈ affineRootWall P b m ↔
      x ∈ affineRootWall P (P.reflectionPerm a b)
        (m - n * P.pairingIn ℤ a b) := by
  change P.coroot' b (reflection P a n x) = (m : K) ↔ _
  rw [affineRootReflection_coroot]
  change _ ↔ P.coroot' (P.reflectionPerm a b) x = _
  rw [Int.cast_sub]
  exact eq_sub_iff_add_eq.symm

/-- A regular affine weight lies on none of the actual integer root walls. -/
def AffineRegular (x : M) : Prop :=
  ∀ a : ι, ∀ z : ℤ, x ∉ affineRootWall P a z

/-- Every affine root reflection preserves affine regularity. -/
theorem affineRegular_reflection (a : ι) (n : ℤ) {x : M}
    (hx : AffineRegular P x) : AffineRegular P (reflection P a n x) := by
  intro b m hm
  exact hx _ _ ((affineRootReflection_mem_wall_iff P a b n m x).mp hm)

/-- Affine regularity is unchanged in either direction by an affine root reflection. -/
theorem affineRegular_reflection_iff (a : ι) (n : ℤ) (x : M) :
    AffineRegular P (reflection P a n x) ↔ AffineRegular P x := by
  constructor
  · intro hx
    simpa only [reflection_involutive P a n x] using
      affineRegular_reflection P a n hx
  · exact affineRegular_reflection P a n

end BGG.RootAffine

