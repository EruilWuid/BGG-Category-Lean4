import BGG.Weight.RationalRootCoordinates
import BGG.Weight.RationalAffineCoordinates
import BGG.Weight.RationalRootExtension

/-! Actual affine root words and faithful transfer of their equations from the real realization. -/
noncomputable section
namespace BGG.RootAffine
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N)

/-- An actual permutation word in integer affine root reflections. -/
def reflectionWord (w : List (ι × ℤ)) : Equiv.Perm M :=
  (w.map (fun a => reflection P a.1 a.2)).prod

@[simp] theorem reflectionWord_nil : reflectionWord P [] = 1 := rfl

@[simp] theorem reflectionWord_cons (a : ι × ℤ) (w : List (ι × ℤ)) :
    reflectionWord P (a :: w) = reflection P a.1 a.2 * reflectionWord P w := rfl

@[simp] theorem reflectionWord_append (w u : List (ι × ℤ)) :
    reflectionWord P (w ++ u) = reflectionWord P w * reflectionWord P u := by
  simp [reflectionWord]

/-- Reversing the word gives its actual inverse, since every root reflection is involutive. -/
@[simp] theorem reflectionWord_reverse (w : List (ι × ℤ)) :
    reflectionWord P w.reverse = (reflectionWord P w)⁻¹ := by
  have hinv (a : ι × ℤ) : (reflection P a.1 a.2)⁻¹ = reflection P a.1 a.2 := by
    apply Equiv.ext
    intro x
    apply (reflection P a.1 a.2).injective
    simpa only [Equiv.Perm.inv_def,Equiv.apply_symm_apply]
      using (reflection_involutive P a.1 a.2 x).symm
  induction w with
  | nil => simp
  | cons a w ih => simp [List.reverse_cons,ih,mul_inv_rev,hinv]

/-- Every such actual word belongs to the actual affine reflection group. -/
theorem reflectionWord_mem_group (w : List (ι × ℤ)) : reflectionWord P w ∈ group P := by
  induction w with
  | nil => exact (group P).one_mem
  | cons a w ih => exact (group P).mul_mem (reflection_mem_group P a.1 a.2) ih

/-- Every element of the generated group admits a finite actual root-label word. -/
theorem exists_reflectionWord_of_mem (g : Equiv.Perm M) (hg : g ∈ group P) :
    ∃ w : List (ι × ℤ), reflectionWord P w = g := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
      obtain ⟨a,rfl⟩ := hg
      exact ⟨[a],by simp⟩
  | one => exact ⟨[],rfl⟩
  | mul g h hg hh ihg ihh =>
      obtain ⟨w,rfl⟩ := ihg
      obtain ⟨u,rfl⟩ := ihh
      exact ⟨w ++ u,reflectionWord_append P w u⟩
  | inv g hg ih =>
      obtain ⟨w,rfl⟩ := ih
      exact ⟨w.reverse,reflectionWord_reverse P w⟩
end BGG.RootAffine

namespace BGG.Weight.RationalRootBasis
open Module
open scoped BigOperators
open BGG.RootAffine BGG.Weight.RationalAffine
variable {ι I K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [Module ℚ M] [IsScalarTower ℚ K M]
  [AddCommGroup N] [Module K N] [Module ℚ N] [IsScalarTower ℚ K N]
  [Fintype I] [DecidableEq I]
  (P : RootPairing ι K M N) [P.IsRootSystem] [P.IsCrystallographic]
  (b : Basis I ℚ (P.rootSpan ℚ))
attribute [local instance] rationalPairingValued
local notation "PQ" => P.restrictScalars ℚ
local notation "PR" => RationalRootExtension.extend b PQ

/-- Actual original-field root words are intertwined by the genuine original basis coordinates. -/
theorem original_word_coordinates (w : List (ι × ℤ)) (x : M) :
    (fun i => (originalBasis P b).repr (reflectionWord P w x) i) =
      scalarWord K (rootCoefficients P b) (corootCoefficients P b) w
        (fun i => (originalBasis P b).repr x i) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      ext i
      change (originalBasis P b).repr
          (reflection P a.1 a.2 (reflectionWord P w x)) i =
        scalarReflection K (rootCoefficients P b a.1) (corootCoefficients P b a.1) a.2
          (scalarWord K (rootCoefficients P b) (corootCoefficients P b) w
            (fun j => (originalBasis P b).repr x j)) i
      rw [reflection_coordinates,scalarReflection_apply,← ih]

/-- The actual extended real roots are precisely the rational root columns. -/
theorem extended_root_coordinates (a : ι) (i : I) :
    (PR).root a i = (rootCoefficients P b a i : ℝ) := rfl

/-- The actual extended coroot functional is precisely the rational row map. -/
theorem extended_coroot_eq_row (a : ι) :
    (PR).coroot' a = row ℝ (corootCoefficients P b a) := by
  apply (Pi.basisFun ℝ I).ext
  intro i
  change RationalRootExtension.functional b ((PQ).toLinearMap.flip ((PQ).coroot a))
    (Pi.basisFun ℝ I i) = row ℝ (corootCoefficients P b a) (Pi.basisFun ℝ I i)
  rw [RationalRootExtension.functional_basis,row_apply]
  simp [corootCoefficients,Pi.basisFun_apply,Pi.single_apply,LinearMap.flip_apply] <;> rfl

/-- The actual real affine root reflection is the scalar extension of its rational rank-one formula. -/
theorem extended_reflection_apply (a : ι) (n : ℤ) (x : I → ℝ) :
    reflection PR a n x =
      scalarReflection ℝ (rootCoefficients P b a) (corootCoefficients P b a) n x := by
  ext i
  simp only [BGG.RootAffine.reflection_apply,RootPairing.reflection_apply,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,zsmul_eq_mul,extended_coroot_eq_row,row_apply,
    extended_root_coordinates,scalarReflection_apply,Pi.mul_apply,Pi.intCast_apply]

/-- Every actual word in the real extension equals its rational scalar-word map pointwise. -/
theorem extended_word_apply (w : List (ι × ℤ)) (x : I → ℝ) :
    reflectionWord PR w x =
      scalarWord ℝ (rootCoefficients P b) (corootCoefficients P b) w x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      change reflection PR a.1 a.2 (reflectionWord PR w x) =
        scalarReflection ℝ (rootCoefficients P b a.1) (corootCoefficients P b a.1) a.2
          (scalarWord ℝ (rootCoefficients P b) (corootCoefficients P b) w x)
      rw [extended_reflection_apply,ih]

/-- Equality of actual real permutation words supplies equality of the genuine real affine maps. -/
theorem scalarWord_real_eq_of_extended_eq (w u : List (ι × ℤ))
    (h : reflectionWord PR w = reflectionWord PR u) :
    scalarWord ℝ (rootCoefficients P b) (corootCoefficients P b) w =
      scalarWord ℝ (rootCoefficients P b) (corootCoefficients P b) u := by
  apply AffineMap.ext
  intro x
  rw [← extended_word_apply,← extended_word_apply,h]

/-- Actual real word equations faithfully transfer to the original characteristic-zero field.
No embedding of the original field into the reals is used. -/
theorem reflectionWord_eq_of_extended_eq (w u : List (ι × ℤ))
    (h : reflectionWord PR w = reflectionWord PR u) : reflectionWord P w = reflectionWord P u := by
  have hs := scalarWord_eq_of_real K (rootCoefficients P b) (corootCoefficients P b) w u
    (scalarWord_real_eq_of_extended_eq P b w u h)
  apply Equiv.ext
  intro x
  apply (originalBasis P b).repr.injective
  ext i
  have hw := congrFun (original_word_coordinates P b w x) i
  have hu := congrFun (original_word_coordinates P b u x) i
  rw [hw,hu,hs]
end BGG.Weight.RationalRootBasis


