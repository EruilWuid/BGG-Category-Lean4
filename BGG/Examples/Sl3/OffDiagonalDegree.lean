import BGG.Examples.Sl3.GammaPBW
import BGG.Center.ShapovalovDegree

/-! The suggestion following the degree calculation in §5.9 cannot hold for
different word lengths. This counterexample uses the very same pair as §5.8. -/
set_option Elab.async false
noncomputable section
namespace BGG.Examples.Sl3
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.lieRingModule Verma.lieModule
local notation "Δ" => standardBase
local notation "U" => UniversalEnvelopingAlgebra ℂ Algebra
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "G" => generatorBasis cartan Δ
local notation "a₀" => simpleIndex 0
local notation "a₁" => simpleIndex 1
local notation "Wt" => cartan →ₗ[ℂ] ℂ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open BGG.PBW
local notation "N" => nNeg cartan Δ
local notation "UN" => UniversalEnvelopingAlgebra ℂ (N)
local notation "Y₀" => Center.negativeSimple cartan Δ (a₀)
local notation "Y₁" => Center.negativeSimple cartan Δ (a₁)
local notation "H₀" => (simpleCoroot 0 : Algebra)
local notation "j₋" => PBW.envelopingMap (LieSubalgebra.incl (nNeg cartan Δ))

def gramEntry (u v : OrderedWord 3) :=
  Shapovalov.universalPairing cartan Δ (j₋ (orderedMonomialBasis lowerRootBasis u))
    (j₋ (orderedMonomialBasis lowerRootBasis v))

theorem cross_entry : gramEntry pairWord gammaWord = -ι (simpleCoroot 1) := by
  rw [gramEntry,ordered_pair_equal,ordered_gamma_equal]
  change rankTwoUniversalGram 0 1 = _
  rw [rankTwoUniversalGram_eq]
  rfl

theorem cross_polynomial :
    Center.cartanPolynomial cartan Δ (gramEntry pairWord gammaWord) =
      -MvPolynomial.X (a₁) := by
  rw [cross_entry,map_neg,Center.cartanPolynomial_iota,← generator_simple_h,
    ← Center.cartanBasis_apply,Center.cartanPolynomialGenerator,Module.Basis.constr_basis]

theorem cross_degree :
    (Center.cartanPolynomial cartan Δ (gramEntry pairWord gammaWord)).totalDegree = 1 := by
  rw [cross_polynomial,MvPolynomial.totalDegree_neg,MvPolynomial.totalDegree_X]

theorem both_negative_gamma :
    orderedMonomialBasis lowerRootBasis pairWord ∈ Verma.negativePiece cartan Δ (-rootWeight 0 2) ∧
    orderedMonomialBasis lowerRootBasis gammaWord ∈ Verma.negativePiece cartan Δ (-rootWeight 0 2) := by
  rw [ordered_pair_equal,ordered_gamma_equal,← negative_gamma,
    ← negativeGammaBasis_apply,← negativeGammaBasis_apply]
  exact ⟨(negativeGammaBasis 0).property,(negativeGammaBasis 1).property⟩

/-- Distinct ordered words in one homogeneous component attain equality in
the bound by the shorter word length. -/
theorem strict_minimum_counterexample :
    ∃ u v : OrderedWord 3,
      orderedMonomialBasis lowerRootBasis u ∈ Verma.negativePiece cartan Δ (-rootWeight 0 2) ∧
      orderedMonomialBasis lowerRootBasis v ∈ Verma.negativePiece cartan Δ (-rootWeight 0 2) ∧
      u ≠ v ∧ u.val.length = 2 ∧ v.val.length = 1 ∧
      (Center.cartanPolynomial cartan Δ (gramEntry u v)).totalDegree =
        min u.val.length v.val.length := by
  refine ⟨pairWord,gammaWord,both_negative_gamma.1,both_negative_gamma.2,?_,rfl,rfl,cross_degree⟩
  intro h
  exact (by decide : (2:ℕ) ≠ 1) (congrArg (fun x : OrderedWord 3 => x.val.length) h)

end BGG.Examples.Sl3
