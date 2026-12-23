import BGG.Examples.Sl3.NegativeGammaBasis
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! An ordered basis of the actual negative nilradical containing the three root vectors of §4.12. -/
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

def lowerRootFamily : Fin 3 → N := ![Y₀,Y₁,⁅Y₁,Y₀⁆]

theorem gamma_letter : ι (lowerRootFamily 2) = rankTwoNegative 1 := by
  change ι (⁅Y₁,Y₀⁆ : N) = Verma.pbwEquiv cartan Δ 0 (Verma.rankTwoSecond cartan Δ 0 (a₀) (a₁))
  rw [LieHom.map_lie,Ring.lie_def,Verma.pbwEquiv_rankTwoSecond]

theorem lowerRoot_ne (i : Fin 3) : (lowerRootFamily i : Algebra) ≠ 0 := by
  fin_cases i
  · exact ((G).sl2 (a₀)).f_ne_zero
  · exact ((G).sl2 (a₁)).f_ne_zero
  · change (lowerRootFamily 2 : Algebra) ≠ 0
    intro hz
    have h0 : lowerRootFamily 2 = 0 := Subtype.ext hz
    apply (negativeGammaBasis.linearIndependent.ne_zero 1)
    apply Subtype.ext
    rw [negativeGammaBasis_apply,← gamma_letter,h0,map_zero]
    rfl

theorem bracket_h₀ (i : Fin 2) :
    ⁅H₀,(G).f (simpleIndex i)⁆ =
      -simpleRoot i (simpleCoroot 0) • (G).f (simpleIndex i) := by
  have he := (G).baseSupp_apply_smul_f (simpleIndex i) ((G).h' (a₀))
  rw [generator_simple_root,generator_simple_h] at he
  exact (neg_eq_iff_eq_neg.mpr he).symm.trans (neg_smul _ _).symm

theorem lowerRoot_weight (i : Fin 3) :
    ⁅H₀,(lowerRootFamily i : Algebra)⁆ =
      (![-2,1,-1] i : ℂ) • (lowerRootFamily i : Algebra) := by
  have h₁ : ⁅H₀,(G).f (a₀)⁆ = (-2:ℂ) • (G).f (a₀) := by
    rw [bracket_h₀,simpleRoot_simpleCoroot,ite_eq_left rfl]
  have h₂ : ⁅H₀,(G).f (a₁)⁆ = (1:ℂ) • (G).f (a₁) := by
    rw [bracket_h₀,simpleRoot_simpleCoroot,ite_eq_right (by decide),neg_neg]
  fin_cases i
  · exact h₁
  · exact h₂
  · change ⁅H₀,⁅(G).f (a₁),(G).f (a₀)⁆⁆ = (-1:ℂ) • ⁅(G).f (a₁),(G).f (a₀)⁆
    rw [leibniz_lie,h₁,h₂,smul_lie,lie_smul]
    module

theorem lowerRoot_independent : LinearIndependent ℂ lowerRootFamily := by
  apply LinearIndependent.of_comp (N).subtype
  let ν : Fin 3 → ℂ := ![-2,1,-1]
  have hi : Function.Injective ν := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [ν] at he
  apply (LieAlgebra.ad ℂ Algebra (H₀)).eigenvectors_linearIndependent' ν hi
  intro i
  exact ⟨Module.End.mem_eigenspace_iff.mpr (lowerRoot_weight i),lowerRoot_ne i⟩

def lowerRootBasis : Basis (Fin 3) ℂ (N) :=
  basisOfLinearIndependentOfCardEqFinrank lowerRoot_independent
    (by simpa using Fintype.card_congr negativeLetterIndex)

@[simp] theorem lowerRootBasis_apply (i : Fin 3) : lowerRootBasis i = lowerRootFamily i := by
  rw [lowerRootBasis,coe_basisOfLinearIndependentOfCardEqFinrank]

def pairWord : OrderedWord 3 := ⟨[0,1],List.sortedLE_iff_pairwise.mpr (by decide)⟩
def gammaWord : OrderedWord 3 := ⟨[2],List.sortedLE_iff_pairwise.mpr (by decide)⟩

theorem ordered_pair_equal :
    orderedMonomialBasis lowerRootBasis pairWord = rankTwoNegative 0 := by
  change _ = Verma.pbwEquiv cartan Δ 0 (Verma.rankTwoFirst cartan Δ 0 (a₀) (a₁))
  rw [Verma.pbwEquiv_rankTwoFirst,orderedMonomialBasis_apply]
  simp only [pairWord,word_cons,word_nil,mul_one,lowerRootBasis_apply]
  rfl

theorem ordered_gamma_equal :
    orderedMonomialBasis lowerRootBasis gammaWord = rankTwoNegative 1 := by
  rw [orderedMonomialBasis_apply]
  simp only [gammaWord,word_cons,word_nil,mul_one,lowerRootBasis_apply,gamma_letter]

end BGG.Examples.Sl3
