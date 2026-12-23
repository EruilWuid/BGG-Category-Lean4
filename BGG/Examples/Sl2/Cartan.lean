import BGG.Examples.Sl2.GeneralHighestWeight
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Lie.Weights.RootSystem

/-! Standard Cartan data and Killing form for the concrete two by two matrices. -/
noncomputable section
namespace BGG.Sl2
open Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "H" => diagonalSubalgebra
set_option maxHeartbeats 1500000

/-- Coordinates in the order h,e,f. -/
def coordinates : Algebra ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x.val 0 0, x.val 0 1, x.val 1 0]
  invFun c := c 0 • h + c 1 • e + c 2 • f
  left_inv x := (decompose x).symm
  right_inv c := by ext i; fin_cases i <;> simp [h,e,f,Matrix.single]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

def standardBasis : Basis (Fin 3) ℂ Algebra :=
  (Pi.basisFun ℂ (Fin 3)).map coordinates.symm

theorem killing_eq (x y : Algebra) :
    killingForm ℂ Algebra x y = 8 * x.val 0 0 * y.val 0 0 +
      4 * (x.val 0 1 * y.val 1 0 + x.val 1 0 * y.val 0 1) := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ standardBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    LinearMap.comp_apply, LieAlgebra.ad_apply]
  simp [standardBasis, Basis.map_repr, Pi.basisFun_apply, coordinates, Pi.single_apply,
    Fin.sum_univ_succ, h, e, f, Matrix.single, Ring.lie_def, Matrix.mul_apply, diagonal]
  ring

theorem killing_separating (x : Algebra) (hx : ∀ y, killingForm ℂ Algebra x y = 0) : x = 0 := by
  have hh := hx h
  have he := hx e
  have hf := hx f
  norm_num [killing_eq,h,e,f,Matrix.single] at hh he hf
  rw [decompose x,hh,hf,he]
  simp

instance algebra_isKilling : LieAlgebra.IsKilling ℂ Algebra where
  killingCompl_top_eq_bot := by
    apply le_antisymm _ bot_le
    intro x hx
    apply killing_separating x
    intro y
    have he := (LieModule.traceForm_isSymm ℂ Algebra Algebra).eq x y
    change killingForm ℂ Algebra x y = killingForm ℂ Algebra y x at he
    rw [he]
    exact ((LieIdeal.mem_killingCompl ℂ Algebra ⊤).mp hx) y (by trivial)

instance algebra_hasTrivialRadical : LieAlgebra.HasTrivialRadical ℂ Algebra := inferInstance

instance diagonal_abelian : IsLieAbelian H where
  trivial x y := by
    apply Subtype.ext
    change ⁅x.val,y.val⁆ = 0
    rw [diagonal_eq_smul x,diagonal_eq_smul y,smul_lie,lie_smul,lie_self,smul_zero,smul_zero]

theorem diagonal_normalizer : diagonalSubalgebra.normalizer = H := by
  refine le_antisymm ?_ diagonalSubalgebra.le_normalizer
  intro x hx
  have hm := (diagonalSubalgebra.mem_normalizer_iff' x).mp hx h hInDiagonal.property
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  have hu := congrArg (fun y : Algebra => y.val 0 1) hc
  have hl := congrArg (fun y : Algebra => y.val 1 0) hc
  norm_num [h, Matrix.single, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] at hu hl
  have hu' : x.val 0 1 = 0 := by linear_combination (-1/2 : ℂ) * hu
  have hl' : x.val 1 0 = 0 := by linear_combination (1/2 : ℂ) * hl
  rw [decompose x,hu',hl',zero_smul,zero_smul,add_zero,add_zero]
  exact diagonalSubalgebra.smul_mem _ hInDiagonal.property

instance diagonal_isCartan : diagonalSubalgebra.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := diagonal_normalizer

instance diagonal_isTriangularizable : LieModule.IsTriangularizable ℂ H Algebra := inferInstance

theorem weight_ext {μ ν : H →ₗ[ℂ] ℂ} (he : μ hInDiagonal = ν hInDiagonal) : μ = ν := by
  ext x
  have hx : x = x.val.val 0 0 • hInDiagonal := Subtype.ext (diagonal_eq_smul x)
  rw [hx,map_smul,map_smul,he]

theorem diagonalWeight_surjective : Function.Surjective diagonalWeight :=
  fun μ => ⟨μ hInDiagonal, weight_ext (diagonalWeight_h _)⟩

end BGG.Sl2
