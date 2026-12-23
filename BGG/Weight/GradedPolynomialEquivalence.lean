import BGG.Weight.GradedPolynomialGeneration
import BGG.Weight.GradedPolynomialIndependence
import BGG.Weight.PolynomialDerivativeRelations
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! A graded subalgebra with a homogeneous free basis as above is a
polynomial algebra. The independent differential coordinates give
injectivity of substitution without a polynomiality hypothesis. -/
set_option Elab.async false
noncomputable section
namespace BGG.GradedPolynomialExtension
open Module MvPolynomial
open scoped Classical
variable {K σ ι : Type*} [Field K] {A : Subalgebra K (MvPolynomial σ K)}
local notation "P" => MvPolynomial σ K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {E : Data A ι} {J : Type*} [Fintype J] (s : Selection E J)

open BGG.PolynomialDerivativeRelations
variable [Fintype ι] [Fintype σ] [CharZero K]

omit [CharZero K] [Fintype σ] in
theorem relation_derivative (p : MvPolynomial J K)
    (hp : aeval s.poly p = 0) (j : J) : aeval s.poly (pderiv j p) = 0 := by
  let a := fun i => invariantEval s (pderiv i p)
  have he (k : σ) : ∑ i, (a i).val * pderiv k (s.poly i) = 0 := by
    simp only [a,invariantEval_val,← chain,hp,map_zero]
  have h := differentials_independent s a he j
  rw [← invariantEval_val]
  exact congrArg Subtype.val h

theorem selected_independent : AlgebraicIndependent K s.poly :=
  algebraicIndependent_iff_injective_aeval.mpr
    (substitution_injective s.poly (relation_derivative s))

theorem invariantEval_injective : Function.Injective (invariantEval s) := by
  intro p q he
  apply (algebraicIndependent_iff_injective_aeval.mp (selected_independent s))
  rw [← invariantEval_val,← invariantEval_val,he]

def polynomialEquiv : MvPolynomial J K ≃ₐ[K] A :=
  AlgEquiv.ofBijective (invariantEval s)
    ⟨invariantEval_injective s,invariantEval_surjective s⟩

theorem polynomialEquiv_apply (q : MvPolynomial J K) :
    (polynomialEquiv s q).val = aeval s.poly q :=
  invariantEval_val s q

theorem polynomialEquiv_X (j : J) : (polynomialEquiv s (X j)).val = s.poly j := by
  rw [polynomialEquiv_apply,aeval_X]

end BGG.GradedPolynomialExtension
