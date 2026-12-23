import BGG.Weight.WeylGraphAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Injectivity of the characteristic evaluation map of the actual Weyl root graph. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight WeylDimensionAlternant
open scoped TensorProduct Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "R" => ordinaryInvariants H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "G" => weylGraphAlgebra H Δ
local notation "F" => weylAlgebraAction H Δ
local notation "D" => weylDividedDifference H Δ
local notation "S" => schubertPolynomial H Δ
local notation "len" => weylLength H Δ

attribute [local instance] finiteWeyl fintypeWeyl
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 230000

theorem weylAlgebraAction_one (p : A) : F (1:W) p = p := by
  simp only [weylAlgebraAction_apply,map_one,Module.End.one_apply]

theorem weylAlgebraAction_injective (w : W) : Function.Injective (F w) := by
  have h : Function.LeftInverse (F w⁻¹) (F w) := by
    intro p
    rw [← weylAlgebraAction_mul,inv_mul_cancel,weylAlgebraAction_one]
  exact h.injective

/-- Coefficient relations among all Weyl evaluations remain valid after one divided difference. -/
private theorem orbitRelation_dividedDifference {ι : Type*} [Fintype ι] (c p : ι → A)
    (h : ∀ w : W, ∑ j, c j * F w (p j) = 0) (i : Δ.support) (w : W) :
    ∑ j, c j * F w (dividedDifference H Δ i (p j)) = 0 := by
  have hu : F w (line H Δ i) ≠ 0 := by
    intro hz
    exact line_ne_zero H Δ i ((weylAlgebraAction_injective H Δ w) (hz.trans (map_zero (F w)).symm))
  apply mul_left_cancel₀ hu
  rw [mul_zero,Finset.mul_sum]
  have hm (j : ι) : F w (line H Δ i) * (c j * F w (dividedDifference H Δ i (p j))) =
      c j * F w (p j) - c j * F (w*weylSimple H Δ i) (p j) := by
    rw [mul_left_comm,← map_mul,line_mul_dividedDifference,map_sub,mul_sub,weylAlgebraAction_mul]
    rfl
  simp only [hm,Finset.sum_sub_distrib,h,sub_self]

/-- Apply a composed divided difference to the polynomial arguments of a Weyl evaluation relation. -/
theorem orbitRelation_dividedDifferenceWord {ι : Type*} [Fintype ι] (c p : ι → A)
    (h : ∀ w : W, ∑ j, c j * F w (p j) = 0) (a : List Δ.support) (w : W) :
    ∑ j, c j * F w (dividedDifferenceWord H Δ a (p j)) = 0 := by
  induction a generalizing w with
  | nil => simpa only [dividedDifferenceWord_nil] using h w
  | cons i a ih =>
    simp only [dividedDifferenceWord_cons]
    exact orbitRelation_dividedDifference H Δ c (fun j => dividedDifferenceWord H Δ a (p j)) ih i w

/-- Evaluation of a root-congruence tuple at a fixed actual Weyl vertex. -/
private def vertexEvaluation (w : W) : G →ₗ[A] A where
  toFun f := f.val w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The characteristic map is injective over the polynomial ring, using the triangular evaluations. -/
theorem graphCharacteristic_injective : Function.Injective (graphCharacteristic H Δ) := by
  let T := graphCharacteristic H Δ
  have hker (x : A ⊗[R] A) (hx : T x = 0) : x = 0 := by
    let b := (schubertBasis H Δ).baseChange A
    let c : W → A := b.equivFun x
    have hf (g : W) : ∑ w : W, c w * F g (S w) = 0 := by
      let f := (vertexEvaluation H Δ g).comp T.toLinearMap
      have he := congrArg f (b.sum_equivFun x)
      have hx' : f x = 0 := by
        change vertexEvaluation H Δ g (T x) = 0
        rw [hx,map_zero]
      rw [hx',map_sum] at he
      calc
        _ = ∑ w : W, f (c w • b w) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [map_smul]
          change c w * F g (S w) = c w * (T (b w)).val g
          rw [show b w = (1:A) ⊗ₜ[R] (schubertBasis H Δ) w from Basis.baseChange_apply A _ w,
            graphCharacteristic_tmul,one_mul,schubertBasis_apply]
        _ = 0 := he
    have hc : c = 0 := by
      by_contra hn
      have ht : ((Finset.univ : Finset W).filter (fun w => c w ≠ 0)).Nonempty := by
        by_contra h
        apply hn
        funext w
        by_contra hne
        exact h ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩⟩
      obtain ⟨v,hv,hvmax⟩ := Finset.exists_max_image _ (weylLength H Δ) ht
      have he := orbitRelation_dividedDifferenceWord H Δ c (S) hf
        (exists_weylReduced H Δ v).choose 1
      change ∑ w : W, c w * F (1:W) (D v (S w)) = 0 at he
      rw [Finset.sum_eq_single v] at he
      · rw [weylAlgebraAction_one,dividedDifference_schubertPolynomial H Δ v v le_rfl,ite_eq_left rfl,mul_one] at he
        exact (Finset.mem_filter.mp hv).2 he
      · intro w _ hne
        by_cases hl : len w ≤ len v
        · rw [weylAlgebraAction_one,dividedDifference_schubertPolynomial H Δ v w hl,ite_eq_right (Ne.symm hne),mul_zero]
        · have hz : c w = 0 := by
            by_contra hne'
            exact hl (hvmax w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne'⟩))
          rw [hz,zero_mul]
      · simp
    exact b.equivFun.injective (hc.trans b.equivFun.map_zero.symm)
  intro x y hxy
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub,hxy,sub_self]

end BGG.Center.WeylReflectionPolynomial
