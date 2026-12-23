import BGG.Examples.Sl2.TranslationWeights
import BGG.Weight.IntegralSimpleSigns

/-! The rank one parameters exhaust the regular antidominant source
weights compatible with the wall -ρ. -/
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


theorem regular_antidominant_iff (lam : Wt) :
    RegularAntidominantIntegral H Δ lam ↔ ∃! k : ℕ, lam = w (-(k:ℂ)-2) := by
  constructor
  · intro hl
    obtain ⟨n,hn,he⟩ := hl simpleIndex
    change (lam + Center.rho H Δ) ((rootSystem H).coroot alpha) = _ at he
    rw [coroot_alpha,LinearMap.add_apply,rho_h] at he
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.cast_succ] at he
    have hk : lam = w (-(k:ℂ)-2) := by
      apply weight_ext
      rw [diagonalWeight_h]
      linear_combination he
    refine ⟨k,hk,?_⟩
    intro l hl'
    have ht := DFunLike.congr_fun (hl'.symm.trans hk) hInDiagonal
    rw [diagonalWeight_h,diagonalWeight_h] at ht
    exact Nat.cast_injective (R:=ℂ) (neg_injective (sub_left_inj.mp ht))
  · rintro ⟨k,rfl,_⟩
    intro i
    refine ⟨k+1,Nat.succ_pos k,?_⟩
    rw [simpleIndex_unique i,show simpleIndex.val = alpha from rfl,coroot_alpha,
      LinearMap.add_apply,diagonalWeight_h,rho_h,Nat.cast_succ]
    ring

theorem compatible_regular_antidominant (lam : Wt)
    (hc : Center.IntegralWeight H Δ (ω-lam)) (ha : ShiftedAntidominant H Δ lam)
    (hr : lam ≠ ω) : RegularAntidominantIntegral H Δ lam := by
  obtain ⟨z,hz⟩ := hc simpleIndex
  rw [h_simple,LinearMap.sub_apply,diagonalWeight_h] at hz
  have he : (lam + Center.rho H Δ) ((rootSystem H).coroot alpha) = -(z:ℂ) := by
    rw [coroot_alpha,LinearMap.add_apply,rho_h]
    linear_combination -hz
  have hp : 0 < z := by
    rcases lt_trichotomy z 0 with h|h|h
    · apply False.elim
      apply ha alpha (standardBase.isPos_of_mem_support simpleIndex.property) (-z).toNat (by omega)
      rw [he,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg]
    · apply False.elim
      apply hr
      apply weight_ext
      rw [h,Int.cast_zero,sub_eq_zero] at hz
      rw [diagonalWeight_h,hz]
    · exact h
  intro i
  refine ⟨z.toNat,by omega,?_⟩
  rw [simpleIndex_unique i,show simpleIndex.val = alpha from rfl,he,← Int.cast_natCast,
    Int.toNat_of_nonneg hp.le]

end BGG.Sl2.Translation
