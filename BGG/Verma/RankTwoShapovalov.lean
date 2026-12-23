import BGG.Verma.ShapovalovForm
import BGG.Center.SimpleReflection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The actual rank-two Shapovalov matrix on the two standard degree-(alpha+beta) vectors. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance] lieRingModule lieModule
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
local notation "G" => generatorBasis H Δ
local notation "v" => generator H Δ μ
local notation "B" => shapovalovBilin H Δ μ

/-- The vector f_i f_j v in the actual Verma module. -/
def rankTwoFirst (i j : Δ.support) : Space H Δ μ :=
  ⁅(G).f i, Center.lowerVector H Δ μ j 1⁆

/-- The vector [f_j,f_i]v, with the book's sign convention. -/
def rankTwoSecond (i j : Δ.support) : Space H Δ μ :=
  rankTwoFirst H Δ μ j i - rankTwoFirst H Δ μ i j

/-- Simple lowering can be transposed to the matching simple raising operator. -/
theorem shapovalovBilin_lowering (i : Δ.support) (x y : Space H Δ μ) :
    B ⁅(G).f i,x⁆ y = B x ⁅(G).e i,y⁆ := by
  have he := shapovalovBilin_isContravariant H Δ μ (UniversalEnvelopingAlgebra.ι K ((G).f i)) x y
  rw [LieAntiInvolution.envelopingHom_ι, MulOpposite.unop_op, Chevalley.rootAntiInvolution_f] at he
  exact he

/-- The primitive sl2 calculation after one simple lowering. -/
theorem raising_single_lower (i : Δ.support) :
    ⁅(G).e i, Center.lowerVector H Δ μ i 1⁆ = μ ((G).h' i) • v := by
  rw [show (1 : ℕ) = 0+1 from rfl, Center.lowerVector_succ, Center.lowerVector_zero]
  rw [leibniz_lie, ((G).sl2 i).lie_e_f, (Center.generator_primitive H Δ μ i).lie_e,
    lie_zero, add_zero]
  exact (Center.generator_primitive H Δ μ i).lie_h

/-- The squared length of a simply lowered actual highest vector. -/
theorem shapovalovBilin_single_lower (i : Δ.support) :
    B (Center.lowerVector H Δ μ i 1) (Center.lowerVector H Δ μ i 1) = μ ((G).h' i) := by
  conv_lhs => arg 1; rw [show (1 : ℕ) = 0+1 from rfl, Center.lowerVector_succ, Center.lowerVector_zero]
  rw [shapovalovBilin_lowering, raising_single_lower, map_smul, shapovalovBilin_generator]
  simp

/-- The first simple raising operator on f_i f_j v, for an A2 Cartan entry. -/
theorem raising_rankTwoFirst_left (i j : Δ.support) (hij : i ≠ j)
    (hcartan : (G).baseSupp j ((G).h' i) = -1) :
    ⁅(G).e i, rankTwoFirst H Δ μ i j⁆ =
      (μ ((G).h' i)+1) • Center.lowerVector H Δ μ j 1 := by
  rw [rankTwoFirst, leibniz_lie, ((G).sl2 i).lie_e_f,
    Center.raise_lowerVector_ne H Δ μ j i hij, lie_zero, add_zero]
  have he := Center.lowerVector_weight H Δ μ j 1 ((G).h' i)
  have hh : (((G).h' i : H) : L) = (G).h i := rfl
  rw [hh] at he
  simpa only [Nat.cast_one, one_mul, hcartan, sub_neg_eq_add] using he

/-- The other raising operator commutes through the first lowering. -/
theorem raising_rankTwoFirst_right (i j : Δ.support) (hij : i ≠ j) :
    ⁅(G).e j, rankTwoFirst H Δ μ i j⁆ =
      μ ((G).h' j) • Center.lowerVector H Δ μ i 1 := by
  rw [rankTwoFirst, leibniz_lie, (G).lie_e_f_ne j i hij.symm, zero_lie, zero_add,
    raising_single_lower, lie_smul]
  rfl

/-- Raising [f_j,f_i]v in the first simple direction gives -f_j v. -/
theorem raising_rankTwoSecond_left (i j : Δ.support) (hij : i ≠ j)
    (hcartan : (G).baseSupp j ((G).h' i) = -1) :
    ⁅(G).e i, rankTwoSecond H Δ μ i j⁆ = -Center.lowerVector H Δ μ j 1 := by
  rw [rankTwoSecond, lie_sub, raising_rankTwoFirst_right H Δ μ j i hij.symm,
    raising_rankTwoFirst_left H Δ μ i j hij hcartan]
  module

/-- Raising [f_j,f_i]v in the second simple direction gives f_i v. -/
theorem raising_rankTwoSecond_right (i j : Δ.support) (hij : i ≠ j)
    (hcartan : (G).baseSupp i ((G).h' j) = -1) :
    ⁅(G).e j, rankTwoSecond H Δ μ i j⁆ = Center.lowerVector H Δ μ i 1 := by
  rw [rankTwoSecond, lie_sub, raising_rankTwoFirst_left H Δ μ j i hij.symm hcartan,
    raising_rankTwoFirst_right H Δ μ i j hij]
  module

/-- The first diagonal entry of the actual Gram matrix. -/
theorem rankTwo_pair_first_first (i j : Δ.support) (hij : i ≠ j)
    (hcartan : (G).baseSupp j ((G).h' i) = -1) :
    B (rankTwoFirst H Δ μ i j) (rankTwoFirst H Δ μ i j) =
      (μ ((G).h' i)+1) * μ ((G).h' j) := by
  change B ⁅(G).f i,Center.lowerVector H Δ μ j 1⁆ (rankTwoFirst H Δ μ i j) = _
  rw [shapovalovBilin_lowering, raising_rankTwoFirst_left H Δ μ i j hij hcartan,
    map_smul, shapovalovBilin_single_lower]
  ring

/-- The off-diagonal entry of the actual Gram matrix. -/
theorem rankTwo_pair_first_second (i j : Δ.support) (hij : i ≠ j)
    (hcartan : (G).baseSupp j ((G).h' i) = -1) :
    B (rankTwoFirst H Δ μ i j) (rankTwoSecond H Δ μ i j) = -μ ((G).h' j) := by
  change B ⁅(G).f i,Center.lowerVector H Δ μ j 1⁆ (rankTwoSecond H Δ μ i j) = _
  rw [shapovalovBilin_lowering, raising_rankTwoSecond_left H Δ μ i j hij hcartan,
    map_neg, shapovalovBilin_single_lower]

/-- Symmetry gives the other off-diagonal entry. -/
theorem rankTwo_pair_second_first (i j : Δ.support) (hij : i ≠ j)
    (hcartan : (G).baseSupp j ((G).h' i) = -1) :
    B (rankTwoSecond H Δ μ i j) (rankTwoFirst H Δ μ i j) = -μ ((G).h' j) := by
  rw [shapovalovBilin_symmetric]
  exact rankTwo_pair_first_second H Δ μ i j hij hcartan

/-- The commutator vector has squared length equal to the sum of the two Cartan values. -/
theorem rankTwo_pair_second_second (i j : Δ.support) (hij : i ≠ j)
    (hijCartan : (G).baseSupp j ((G).h' i) = -1)
    (hjiCartan : (G).baseSupp i ((G).h' j) = -1) :
    B (rankTwoSecond H Δ μ i j) (rankTwoSecond H Δ μ i j) =
      μ ((G).h' i) + μ ((G).h' j) := by
  change B (rankTwoFirst H Δ μ j i - rankTwoFirst H Δ μ i j) (rankTwoSecond H Δ μ i j) = _
  rw [map_sub, LinearMap.sub_apply]
  change B ⁅(G).f j,Center.lowerVector H Δ μ i 1⁆ (rankTwoSecond H Δ μ i j) -
    B ⁅(G).f i,Center.lowerVector H Δ μ j 1⁆ (rankTwoSecond H Δ μ i j) = _
  rw [shapovalovBilin_lowering, shapovalovBilin_lowering,
    raising_rankTwoSecond_right H Δ μ i j hij hjiCartan,
    raising_rankTwoSecond_left H Δ μ i j hij hijCartan,
    map_neg, shapovalovBilin_single_lower, shapovalovBilin_single_lower]
  ring

/-- The two chosen actual vectors, before asserting that they form a complete weight-space basis. -/
def rankTwoFamily (i j : Δ.support) : Fin 2 → Space H Δ μ :=
  ![rankTwoFirst H Δ μ i j, rankTwoSecond H Δ μ i j]

/-- The Gram matrix of the two actual vectors for the normalized actual Verma form. -/
def rankTwoGram (i j : Δ.support) : Matrix (Fin 2) (Fin 2) K :=
  fun r s => B (rankTwoFamily H Δ μ i j r) (rankTwoFamily H Δ μ i j s)

/-- The concrete matrix appearing in Humphreys 5.8, at arbitrary highest weight. -/
theorem rankTwoGram_eq (i j : Δ.support) (hij : i ≠ j)
    (hijCartan : (G).baseSupp j ((G).h' i) = -1)
    (hjiCartan : (G).baseSupp i ((G).h' j) = -1) :
    rankTwoGram H Δ μ i j =
      !![(μ ((G).h' i)+1)*μ ((G).h' j), -μ ((G).h' j);
        -μ ((G).h' j), μ ((G).h' i)+μ ((G).h' j)] := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [rankTwoGram, rankTwoFamily, rankTwo_pair_first_first H Δ μ i j hij hijCartan,
      rankTwo_pair_first_second H Δ μ i j hij hijCartan,
      rankTwo_pair_second_first H Δ μ i j hij hijCartan,
      rankTwo_pair_second_second H Δ μ i j hij hijCartan hjiCartan]

/-- The determinant of this actual Gram matrix has the three expected root-wall factors. -/
theorem rankTwoGram_det (i j : Δ.support) (hij : i ≠ j)
    (hijCartan : (G).baseSupp j ((G).h' i) = -1)
    (hjiCartan : (G).baseSupp i ((G).h' j) = -1) :
    (rankTwoGram H Δ μ i j).det =
      μ ((G).h' i) * μ ((G).h' j) * (μ ((G).h' i) + μ ((G).h' j) + 1) := by
  rw [rankTwoGram_eq H Δ μ i j hij hijCartan hjiCartan]
  norm_num [Matrix.det_fin_two]
  ring

end BGG.Verma

