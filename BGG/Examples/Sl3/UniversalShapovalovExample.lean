import BGG.Examples.Sl3.ShapovalovExample
import BGG.Center.CartanCoordinates
import BGG.Verma.RootWallDensity

/-! The actual U(h)-valued A2 matrix in the determinant-formula exercise. -/
noncomputable section
namespace BGG.Examples.Sl3
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
open scoped Classical
local notation "UN" => UniversalEnvelopingAlgebra ℂ (nNeg cartan standardBase)
local notation "UH" => UniversalEnvelopingAlgebra ℂ cartan
local notation "h₀" => UniversalEnvelopingAlgebra.ι ℂ (simpleCoroot 0)
local notation "h₁" => UniversalEnvelopingAlgebra.ι ℂ (simpleCoroot 1)

/-- The two actual negative-enveloping vectors, chosen via their proved independent PBW coordinates. -/
def rankTwoNegative (r : Fin 2) : UN :=
  Verma.pbwEquiv cartan standardBase 0
    (Verma.rankTwoFamily cartan standardBase 0 (simpleIndex 0) (simpleIndex 1) r)

/-- Their action gives the same actual basis vectors at every highest weight. -/
theorem rankTwoNegative_smul (μ : cartan →ₗ[ℂ] ℂ) (r : Fin 2) :
    envelopingMap (nNeg cartan standardBase).incl (rankTwoNegative r) •
      Verma.generator cartan standardBase μ =
      Verma.rankTwoFamily cartan standardBase μ (simpleIndex 0) (simpleIndex 1) r := by
  rw [← Verma.pbwEquiv_symm_apply]
  exact Verma.rankTwoFamily_transport cartan standardBase 0 μ (simpleIndex 0) (simpleIndex 1) r

/-- The genuine Cartan-enveloping-valued matrix before any highest-weight specialization. -/
def rankTwoUniversalGram : Matrix (Fin 2) (Fin 2) UH :=
  fun r s => Shapovalov.universalPairing cartan standardBase
    (envelopingMap (nNeg cartan standardBase).incl (rankTwoNegative r))
    (envelopingMap (nNeg cartan standardBase).incl (rankTwoNegative s))

/-- Evaluation of the genuine universal matrix recovers the actual basis Gram matrix. -/
theorem rankTwoUniversalGram_eval (μ : cartan →ₗ[ℂ] ℂ) (r s : Fin 2) :
    Center.cartanEvaluation cartan standardBase μ (rankTwoUniversalGram r s) =
      Verma.rankTwoGram cartan standardBase μ (simpleIndex 0) (simpleIndex 1) r s := by
  have he : Verma.shapovalovBilin cartan standardBase μ
      (envelopingMap (nNeg cartan standardBase).incl (rankTwoNegative r) • Verma.generator cartan standardBase μ)
      (envelopingMap (nNeg cartan standardBase).incl (rankTwoNegative s) • Verma.generator cartan standardBase μ) =
      Center.cartanEvaluation cartan standardBase μ (rankTwoUniversalGram r s) := by
    change Shapovalov.scalarPairing cartan standardBase μ
      (envelopingMap (nNeg cartan standardBase).incl (rankTwoNegative r)*1)
      (envelopingMap (nNeg cartan standardBase).incl (rankTwoNegative s)*1) = _
    simp only [mul_one,Shapovalov.scalarPairing_apply,rankTwoUniversalGram]
  rw [rankTwoNegative_smul,rankTwoNegative_smul] at he
  exact he.symm

set_option maxHeartbeats 800000 in
/-- All actual Cartan-weight evaluations jointly detect elements of the actual Cartan enveloping algebra. -/
theorem cartanEvaluation_ext (a b : UH)
    (h : ∀ μ : cartan →ₗ[ℂ] ℂ, Center.cartanEvaluation cartan standardBase μ a =
      Center.cartanEvaluation cartan standardBase μ b) : a=b := by
  apply (Center.cartanPolynomialEquiv cartan standardBase).injective
  change Center.cartanPolynomial cartan standardBase a = Center.cartanPolynomial cartan standardBase b
  apply MvPolynomial.funext
  intro x
  let μ := Verma.weightOfCoordinates cartan standardBase x
  have he := h μ
  rw [← Center.eval_cartanPolynomial,← Center.eval_cartanPolynomial] at he
  have hx : (fun i => μ ((generatorBasis cartan standardBase).h' i)) = x := by
    funext i
    rw [← Center.cartanBasis_apply]
    exact (Center.cartanBasis cartan standardBase).constr_basis ℂ x i
  rw [hx] at he
  simpa only [MvPolynomial.aeval_eq_eval] using he

/-- The book's displayed matrix is an identity in U(h), not only an equality after scalar evaluation. -/
theorem rankTwoUniversalGram_eq :
    rankTwoUniversalGram = !![h₀*h₁+h₁,-h₁;-h₁,h₀+h₁] := by
  ext r s
  apply cartanEvaluation_ext
  intro μ
  rw [rankTwoUniversalGram_eval]
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A r s) (actual_shapovalov_matrix μ)
  have eh (i : Fin 2) : Center.cartanEvaluation cartan standardBase μ
      (UniversalEnvelopingAlgebra.ι ℂ (simpleCoroot i)) = μ (simpleCoroot i) :=
    Center.cartanEvaluation_iota cartan standardBase μ (simpleCoroot i)
  fin_cases r <;> fin_cases s
  · change _ = Center.cartanEvaluation cartan standardBase μ (h₀*h₁+h₁)
    rw [map_add,map_mul,eh,eh]
    change _ = (μ (simpleCoroot 0)+1)*μ (simpleCoroot 1) at he
    rw [he]
    ring
  · change _ = Center.cartanEvaluation cartan standardBase μ (-h₁)
    rw [map_neg,eh]
    exact he
  · change _ = Center.cartanEvaluation cartan standardBase μ (-h₁)
    rw [map_neg,eh]
    exact he
  · change _ = Center.cartanEvaluation cartan standardBase μ (h₀+h₁)
    rw [map_add,eh,eh]
    exact he

local instance : CommRing UH := Center.cartanEnvelopingCommRing cartan standardBase

/-- The determinant identity holds inside the genuine Cartan enveloping algebra. -/
theorem rankTwoUniversalGram_det :
    rankTwoUniversalGram.det = h₀*h₁*(h₀+h₁+1) := by
  rw [rankTwoUniversalGram_eq]
  norm_num [Matrix.det_fin_two]
  ring

end BGG.Examples.Sl3
