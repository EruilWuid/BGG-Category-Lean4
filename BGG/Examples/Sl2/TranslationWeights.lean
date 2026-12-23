import BGG.Examples.Sl2.TensorProjectiveBlocks
import BGG.Examples.Sl2.OtherBlocks
import BGG.CategoryO.TranslationIntegralFacet
import BGG.CategoryO.TranslationAdjunction

/-! Weight parameters of the rank one translations in §§7.2, 7.7 and 7.15.
The regular block is indexed by its antidominant weight -m-2. -/
set_option Elab.async false
noncomputable section
namespace BGG.Sl2.Translation
open Module LieAlgebra LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryTheory CategoryTheory.Limits BGG.CategoryO BGG.Weight
open BGG.TranslationFunctors BGG.TranslationVermaFiltration
open scoped Classical ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "H" => diagonalSubalgebra
local notation "Δ" => standardBase
local notation "U" => BGG.Sl2.Verma.U
local notation "w" => diagonalWeight
local notation "Wt" => diagonalSubalgebra →ₗ[ℂ] ℂ
local notation "s₁" => weylSimple H Δ simpleIndex
local notation "cc" => Center.centralCharacter H Δ
local notation "C" => CentralCategory H Δ
local notation "J" => centralCategoryToO H Δ
local notation "T" => translation H Δ
local notation "V" => BGG.Verma.Space H Δ
local notation "L₀" => BGG.Verma.SimpleQuotient H Δ
local notation "ω" => w (-1)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable (m : ℕ)
local notation "hiWt" => w (m : ℂ)
local notation "loWt" => w (-(m : ℂ)-2)


theorem wall_eq : ω = -Center.rho H Δ := by
  apply weight_ext
  rw [diagonalWeight_h,LinearMap.neg_apply,rho_h]

theorem wall_fiber (η : Wt) : cc η = cc (ω) ↔ η = ω := by
  rw [central_fiber,show -(-1:ℂ)-2 = -1 by norm_num,or_self]

theorem same_block : cc (hiWt) = cc (loWt) :=
  ((central_fiber (m:ℂ) (loWt)).mpr (Or.inr rfl)).symm

theorem ordinary_reflection (z : ℂ) : (s₁).val.weightEquiv (w z) = w (-z) := by
  change (rootSystem H).reflection alpha (w z) = _
  rw [RootPairing.reflection_apply]
  change w z - w z ((rootSystem H).coroot alpha) • (rootSystem H).root alpha = _
  apply weight_ext
  rw [root_alpha,coroot_alpha,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    diagonalWeight_h,diagonalWeight_h,diagonalWeight_h]
  ring

theorem representative_of_sign (x y : Wt) (h : Center.IntegralWeight H Δ (y-x))
    (k : ℕ) (he : y-x = w k ∨ y-x = w (-(k:ℂ))) : representative H Δ x y h = w k := by
  let a := (Center.exists_dominantIntegral_in_weyl_orbit H Δ h).choose
  have hd : DominantIntegral H Δ (a • (y-x)) := representative_dominant H Δ x y h
  have hv : ∃ b : Center.simpleReflectionGroup H Δ, b • (y-x) = w k := by
    rcases he with hp|hn
    · exact ⟨1,by rw [one_smul,hp]⟩
    · let b : Center.simpleReflectionGroup H Δ := ⟨(s₁).val,by
        rw [Center.simpleReflectionGroup_eq_weylGroup]; exact (s₁).property⟩
      refine ⟨b,?_⟩
      rw [hn]
      change (s₁).val.weightEquiv _ = _
      rw [ordinary_reflection,neg_neg]
  obtain ⟨b,hb⟩ := hv
  have hb' : DominantIntegral H Δ (b • (y-x)) := hb.symm ▸ dominant_nat k
  exact (TranslationAdjunction.dominant_orbit_eq H Δ (y-x) a b hd hb').trans hb

theorem forward_integral : Center.IntegralWeight H Δ (ω-loWt) := by
  intro i
  refine ⟨(m:ℤ)+1,?_⟩
  rw [h_simple,LinearMap.sub_apply,diagonalWeight_h,diagonalWeight_h]
  push_cast
  ring

theorem reverse_integral : Center.IntegralWeight H Δ (loWt-ω) :=
  TranslationAdjunction.reverseCompatible H Δ (loWt) (ω) (forward_integral m)

theorem opposite_integral : Center.IntegralWeight H Δ (loWt-hiWt) := by
  intro i
  refine ⟨-2*((m:ℤ)+1),?_⟩
  rw [h_simple,LinearMap.sub_apply,diagonalWeight_h,diagonalWeight_h]
  push_cast
  ring

theorem forward_representative :
    representative H Δ (loWt) (ω) (forward_integral m) = w ((m+1:ℕ):ℂ) := by
  apply representative_of_sign
  left
  apply weight_ext
  rw [LinearMap.sub_apply,diagonalWeight_h,diagonalWeight_h,diagonalWeight_h,Nat.cast_add,Nat.cast_one]
  ring

theorem reverse_representative :
    representative H Δ (ω) (loWt) (reverse_integral m) = w ((m+1:ℕ):ℂ) := by
  apply representative_of_sign
  right
  apply weight_ext
  rw [LinearMap.sub_apply,diagonalWeight_h,diagonalWeight_h,diagonalWeight_h,Nat.cast_add,Nat.cast_one]
  ring

theorem opposite_representative :
    representative H Δ (hiWt) (loWt) (opposite_integral m) = w ((2*(m+1):ℕ):ℂ) := by
  apply representative_of_sign
  right
  apply weight_ext
  rw [LinearMap.sub_apply,diagonalWeight_h,diagonalWeight_h,diagonalWeight_h]
  push_cast
  ring

end BGG.Sl2.Translation
