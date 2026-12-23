import BGG.Weight.WeylGraphCharacteristicInjective
import BGG.Weight.ReflectionPairDeterminant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The matrix of the Weyl graph evaluation and its reflection divisibilities. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight WeylDimensionAlternant
open scoped TensorProduct Matrix Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "R" => ordinaryInvariants H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "G" => weylGraphAlgebra H Δ
local notation "Φ" => rootSystem H
local notation "F" => weylAlgebraAction H Δ
local notation "S" => schubertPolynomial H Δ
local notation "len" => weylLength H Δ
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "s" => RootPairing.weylGroup.ofIdx (rootSystem H)
local notation "ℓ" => cartanPolynomialGenerator H Δ

attribute [local instance] finiteWeyl fintypeWeyl
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 270000

/-- Entries are the Weyl evaluations of the polynomial representatives. -/
def graphMatrix : Matrix W W A := Matrix.of (fun w v => F w (S v))

/-- The tensor whose left coordinates are the prescribed column coefficients. -/
def graphCoordinateTensor (c : W → A) : A ⊗[R] A :=
  ((schubertBasis H Δ).baseChange A).equivFun.symm c

theorem graphCharacteristic_coordinateTensor (c : W → A) (w : W) :
    (graphCharacteristic H Δ (graphCoordinateTensor H Δ c)).val w = (graphMatrix H Δ *ᵥ c) w := by
  let f : G →ₗ[A] A := { toFun := fun g => g.val w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let T := f.comp (graphCharacteristic H Δ).toLinearMap
  change T (graphCoordinateTensor H Δ c) = _
  rw [graphCoordinateTensor,Basis.equivFun_symm_apply,map_sum,Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_smul,Basis.baseChange_apply,schubertBasis_apply]
  change c v * (graphCharacteristic H Δ ((1:A) ⊗ₜ[R] (S v))).val w = F w (S v) * c v
  rw [graphCharacteristic_tmul,one_mul,mul_comm]

/-- The characteristic matrix has nonzero determinant in the polynomial domain. -/
theorem graphMatrix_det_ne_zero : (graphMatrix H Δ).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := graphMatrix H Δ)).mpr h
  have he : graphCharacteristic H Δ (graphCoordinateTensor H Δ v) = 0 := by
    apply Subtype.ext
    funext w
    rw [graphCharacteristic_coordinateTensor,hMv]
    rfl
  have hz := graphCharacteristic_injective H Δ (he.trans (map_zero _).symm)
  exact hv (((schubertBasis H Δ).baseChange A).equivFun.symm.injective
    (hz.trans (((schubertBasis H Δ).baseChange A).equivFun.symm.map_zero).symm))

theorem graphMatrix_column_mem (v : W) : (fun w : W => graphMatrix H Δ w v) ∈ G :=
  orbitTuple_mem_graph H Δ (S v)

include Δ in
/-- A root reflection is nontrivial because it negates its nonzero coroot line. -/
theorem rootReflection_ne_one (a : H.root) : s a ≠ 1 := by
  intro h
  have hline : F (s a) (rootLine H Δ a) = -rootLine H Δ a := by
    change action H Δ (s a) (ℓ ((Φ).coroot a)) = _
    have ht : (Φ).root a ((Φ).coroot a) = (2:K) := (Φ).root_coroot_two a
    rw [action_rootReflection_generator,ht,two_smul]
    change rootLine H Δ a - (rootLine H Δ a + rootLine H Δ a) = _
    abel
  rw [h,weylAlgebraAction_one] at hline
  have he : (2:A)*rootLine H Δ a = 0 := by linear_combination hline
  exact rootLine_ne_zero H Δ a ((mul_eq_zero.mp he).resolve_left two_ne_zero)

/-- The fixed-point-free root pairings supply the common determinant divisor for every
matrix whose columns satisfy the actual Weyl graph congruences. -/
theorem discriminant_pow_dvd_det (M : Matrix W W A) (hM : ∀ v : W, (fun w => M w v) ∈ G) :
    discriminant H Δ ^ (Fintype.card W/2) ∣ M.det := by
  classical
  let d : DecidableEq W := inferInstance
  letI : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  rw [discriminant,← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro i hi j hj hne
    exact ((rootLine_irreducible H Δ i).isRelPrime_iff_not_dvd.mpr
      (rootLine_not_dvd H Δ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hne)).pow
  · intro a _
    let σ : W → W := fun w => s a*w
    have hi : Function.Involutive σ := by
      intro w
      change s a*(s a*w) = w
      rw [← mul_assoc,weylReflection_mul_self,one_mul]
    have hn (w : W) : σ w ≠ w := by
      intro h
      apply rootReflection_ne_one H Δ a
      exact mul_right_cancel (h.trans (one_mul w).symm)
    have he := ReflectionPairDeterminant.pow_dvd_det σ hi hn _ M (fun w v => hM v a w)
    rw [show (fun x y : W => LinearOrder.toDecidableEq x y) = d from Subsingleton.elim _ _] at he
    exact he

end BGG.Center.WeylReflectionPolynomial
