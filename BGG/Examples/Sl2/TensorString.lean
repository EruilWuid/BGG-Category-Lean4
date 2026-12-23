import BGG.Examples.Sl2.FiniteCharacter

/-! Central characters represented by the finite string m,m-2,...,-m. -/
set_option Elab.async false
noncomputable section
namespace BGG.Sl2
open Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "H" => diagonalSubalgebra
set_option maxHeartbeats 1150000
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
local notation "R" => rootSystem H
local notation "Δ" => standardBase
local notation "U" => Verma.U
local notation "w" => diagonalWeight
open BGG.Weight
local notation "dot" => Center.dotAction H Δ
local notation "s₁" => weylSimple H Δ simpleIndex
local notation "cc" => Center.centralCharacter H Δ
open CategoryTheory BGG.ProjectiveClassification
open scoped ModuleCat.Algebra
local notation "VM" => CategoryO.vermaObject H Δ
local notation "S" => NativeVermaExtensions.simpleObj H Δ
local notation "Pr" => ProjectiveClassification.P H Δ
local notation "DV" => HighestWeightDuality.dualVermaObj H Δ
  (Chevalley.rootAntiInvolution H Δ) (Chevalley.rootAntiInvolution_cartan H Δ)
variable (m : ℕ)
local notation "hiWt" => w (m : ℂ)
local notation "loWt" => w (-(m : ℂ)-2)
set_option backward.isDefEq.respectTransparency false
local notation "Lₘ" => BGG.Verma.SimpleQuotient H Δ (hiWt)
local notation "Eₘ" => Verma.FiniteSpace m

local notation "CharZ" => Subalgebra.center ℂ U →ₐ[ℂ] ℂ

theorem top_in_string : ∃ j, stringWeight m j = hiWt :=
  ⟨⟨0,Nat.zero_lt_succ m⟩,by simp [stringWeight]⟩

theorem reflected_top_absent : ¬ ∃ j, stringWeight m j = loWt := by
  rintro ⟨j,hj⟩
  have hv := DFunLike.congr_fun hj hInDiagonal
  rw [stringWeight,diagonalWeight_h,diagonalWeight_h] at hv
  have he : (m:ℤ) - 2 * (j.val:ℤ) = -(m:ℤ) - 2 := by exact_mod_cast hv
  omega

theorem singular_in_string (a : ℕ) (he : m = 2*a+1) :
    ∃ j, stringWeight m j = w (-1) := by
  refine ⟨⟨a+1,by omega⟩,?_⟩
  unfold stringWeight
  congr 1
  simp only [he,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  ring

/-- For k=m-2j with j positive and k nonnegative, the reflected index is m+1-j. -/
theorem pair_in_string (k j : ℕ) (hj : 0 < j) (he : m = k + 2*j) :
    (∃ a, stringWeight m a = w k) ∧ (∃ a, stringWeight m a = w (-(k:ℂ)-2)) := by
  constructor
  · refine ⟨⟨j,by omega⟩,?_⟩
    unfold stringWeight
    congr 1
    simp only [he,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · refine ⟨⟨k+j+1,by omega⟩,?_⟩
    unfold stringWeight
    congr 1
    simp only [he,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    ring

theorem string_central_iff (ψ : CharZ) :
    (∃ i, cc (stringWeight m i) = ψ) ↔
    cc (hiWt) = ψ ∨
    (∃ a : ℕ, m = 2*a+1 ∧ cc (w (-1)) = ψ) ∨
    (∃ k j : ℕ, 0 < j ∧ m = k+2*j ∧ cc (w k) = ψ) := by
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hz : i.val = 0
    · left
      simp [stringWeight,hz]
    by_cases hle : 2*i.val ≤ m
    · right; right
      refine ⟨m-2*i.val,i.val,by omega,by omega,?_⟩
      rw [stringWeight,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_ofNat]
    by_cases hs : 2*i.val = m+1
    · right; left
      refine ⟨i.val-1,by omega,?_⟩
      have hv : (2:ℂ) * i.val = m+1 := by exact_mod_cast hs
      rw [stringWeight,hv,show (m:ℂ)-((m:ℂ)+1) = -1 by ring]
    · right; right
      let k := 2*i.val-(m+2)
      refine ⟨k,m+1-i.val,by omega,by dsimp [k]; omega,?_⟩
      symm
      apply (central_fiber k _).mpr
      right
      have hk : (k:ℂ) + ((m:ℂ)+2) = 2*i.val := by
        exact_mod_cast (show k + (m+2) = 2*i.val by dsimp [k]; omega)
      rw [stringWeight,← hk,show (m:ℂ) - ((k:ℂ) + ((m:ℂ)+2)) = -(k:ℂ)-2 by ring]
  · rintro (h|⟨a,ha,h⟩|⟨k,j,hj,he,h⟩)
    · obtain ⟨i,hi⟩ := top_in_string m
      exact ⟨i,by rw [hi,h]⟩
    · obtain ⟨i,hi⟩ := singular_in_string m a ha
      exact ⟨i,by rw [hi,h]⟩
    · obtain ⟨i,hi⟩ := (pair_in_string m k j hj he).1
      exact ⟨i,by rw [hi,h]⟩

end BGG.Sl2
