import BGG.Weight.WeylDividedDifferenceHomogeneous
import BGG.Weight.WeylCoinvariantOperators
import BGG.Weight.WeylCoinvariantNilpotence

/-! Homogeneous leading parts of the actual Schubert representatives form a coinvariant basis. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open MvPolynomial Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "Cₒ" => CoinvariantAlgebra H Δ
local notation "Q" => Ideal.Quotient.mk (coinvariantIdeal H Δ)
local notation "len" => weylLength H Δ
local notation "D" => weylDividedDifference H Δ

attribute [local instance] finiteWeyl fintypeWeyl
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

private theorem dividedDifferenceWord_eq_zero_of_degree_lt (w : List Δ.support) (p : A)
    (h : p.totalDegree < w.length) : dividedDifferenceWord H Δ w p = 0 := by
  induction w with
  | nil => exact (Nat.not_lt_zero _ h).elim
  | cons i w ih =>
    rw [dividedDifferenceWord_cons]
    by_cases hw : p.totalDegree < w.length
    · rw [ih hw,map_zero]
    · have hd := dividedDifferenceWord_totalDegree_le H Δ w p
      have h₀ : (dividedDifferenceWord H Δ w p).totalDegree = 0 := by
        simp only [List.length_cons] at h
        omega
      have hc := totalDegree_eq_zero_iff_eq_C.mp h₀
      rw [hc,dividedDifference_eq_zero_iff]
      exact (reflect H Δ i).commutes ((dividedDifferenceWord H Δ w p).coeff 0)

/-- A Weyl divided difference kills every polynomial whose degree is smaller than its length. -/
theorem weylDividedDifference_eq_zero_of_degree_lt (w : W) (p : A)
    (h : p.totalDegree < len w) : D w p = 0 := by
  obtain ⟨a,ha,rfl⟩ := exists_weylReduced H Δ w
  rw [weylDividedDifference_eq_word H Δ a ha]
  exact dividedDifferenceWord_eq_zero_of_degree_lt H Δ a p (h.trans_eq ha)

/-- Keep the homogeneous component of the appropriate degree in the chosen Schubert representative. -/
def homogeneousSchubertPolynomial (w : W) : A :=
  homogeneousComponent (len w) (schubertPolynomial H Δ w)

theorem homogeneousSchubertPolynomial_isHomogeneous (w : W) :
    (homogeneousSchubertPolynomial H Δ w).IsHomogeneous (len w) :=
  homogeneousComponent_isHomogeneous _ _

private def homogeneousSchubertEvaluation (v : W) : Cₒ →ₗ[K] K :=
  (coinvariantAugmentation H Δ).toLinearMap.comp (coinvariantDividedDifference H Δ v)

/-- The operators followed by augmentation are the dual functionals of the
homogeneous Schubert classes. -/
theorem homogeneousSchubertEvaluation_mk (v w : W) :
    homogeneousSchubertEvaluation H Δ v (Q (homogeneousSchubertPolynomial H Δ w)) =
      if v=w then 1 else 0 := by
  change coinvariantAugmentation H Δ (coinvariantDividedDifference H Δ v (Q (homogeneousSchubertPolynomial H Δ w))) = _
  rw [coinvariantDividedDifference_mk,coinvariantAugmentation_mk]
  rcases lt_trichotomy (len w) (len v) with h | h | h
  · have hw := (homogeneousSchubertPolynomial_isHomogeneous H Δ w).totalDegree_le
    rw [weylDividedDifference_eq_zero_of_degree_lt H Δ v _ (hw.trans_lt h),map_zero,if_neg]
    exact fun e => (Nat.ne_of_lt h) (congrArg (len) e).symm
  · rw [homogeneousSchubertPolynomial,show len w = 0+len v from by simpa only [zero_add] using h,weylDividedDifference_homogeneousComponent,
      dividedDifference_schubertPolynomial H Δ v w h.le]
    by_cases hv : v=w
    · rw [if_pos hv,if_pos hv,homogeneousComponent_eq_self (isHomogeneous_one Δ.support K),map_one]
    · rw [if_neg hv,if_neg hv,map_zero,map_zero]
  · let n := len w-len v
    have hp : 0 < n := by dsimp [n]; omega
    have hn : len w = n+len v := by dsimp [n]; omega
    have hne : v≠w := fun e => (Nat.ne_of_lt h) (congrArg (len) e)
    rw [homogeneousSchubertPolynomial,hn,weylDividedDifference_homogeneousComponent,if_neg hne]
    change MvPolynomial.aeval (fun _ : Δ.support => (0:K))
      (homogeneousComponent n (D v (schubertPolynomial H Δ w))) = 0
    rw [MvPolynomial.aeval_zero',Algebra.algebraMap_self_apply,constantCoeff_eq,
      coeff_homogeneousComponent]
    have hz : (0 : Δ.support →₀ ℕ).degree = 0 := by simp [Finsupp.degree]
    rw [hz,if_neg (Nat.ne_of_lt hp)]

private theorem homogeneousSchubertClasses_linearIndependent :
    LinearIndependent K (fun w : W => Q (homogeneousSchubertPolynomial H Δ w)) := by
  let f : Cₒ →ₗ[K] W → K := LinearMap.pi (homogeneousSchubertEvaluation H Δ)
  apply LinearIndependent.of_comp f
  have hf : f ∘ (fun w : W => Q (homogeneousSchubertPolynomial H Δ w)) = Pi.basisFun K W := by
    funext w v
    change homogeneousSchubertEvaluation H Δ v (Q (homogeneousSchubertPolynomial H Δ w)) = _
    rw [homogeneousSchubertEvaluation_mk,Pi.basisFun_apply]
    by_cases h : v=w <;> simp [Pi.single_apply,h]
  rw [hf]
  exact (Pi.basisFun K W).linearIndependent

/-- The actual Weyl coinvariant algebra has the homogeneous Schubert basis. -/
def homogeneousCoinvariantBasis : Basis W K Cₒ :=
  basisOfLinearIndependentOfCardEqFinrank (homogeneousSchubertClasses_linearIndependent H Δ)
    ((Nat.card_eq_fintype_card (α := W)).symm.trans (coinvariant_finrank H Δ).symm)

end BGG.Center.WeylReflectionPolynomial
