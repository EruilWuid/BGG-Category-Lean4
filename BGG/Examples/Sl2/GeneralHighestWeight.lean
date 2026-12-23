import BGG.Lie.Line
import BGG.Lie.Sl2
import BGG.Verma.HighestWeight
import BGG.Examples.Sl2.Quotient

noncomputable section
namespace BGG

namespace Sl2
attribute [local instance 100] LieRing.ofAssociativeRing

def diagonalSubalgebra : LieSubalgebra ℂ Algebra := lieLine h
def positiveSubalgebra : LieSubalgebra ℂ Algebra := lieLine e

def hInDiagonal : diagonalSubalgebra := ⟨h, Submodule.subset_span (by simp)⟩
def eInPositive : positiveSubalgebra := ⟨e, Submodule.subset_span (by simp)⟩

theorem diagonal_eq_smul (x : diagonalSubalgebra) :
    (x : Algebra) = x.val.val 0 0 • h := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.property
  have hc' : c = x.val.val 0 0 := by
    have hh := congrArg (fun y : Algebra => y.val 0 0) hc
    simpa [h, Matrix.single] using hh
  rw [← hc', hc]

theorem positive_eq_smul (x : positiveSubalgebra) :
    (x : Algebra) = x.val.val 0 1 • e := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.property
  have hc' : c = x.val.val 0 1 := by
    have hh := congrArg (fun y : Algebra => y.val 0 1) hc
    simpa [e, Matrix.single] using hh
  rw [← hc', hc]

/-- The functional μh* on the diagonal Cartan line. -/
def diagonalWeight (μ : ℂ) : diagonalSubalgebra →ₗ[ℂ] ℂ where
  toFun x := μ * x.val.val 0 0
  map_add' x y := by simp [mul_add]
  map_smul' c x := by simp [mul_left_comm]

@[simp] theorem diagonalWeight_h (μ : ℂ) : diagonalWeight μ hInDiagonal = μ := by
  simp [diagonalWeight, hInDiagonal, h, Matrix.single]

namespace Verma

theorem generator_isHighestWeight (μ : ℂ) :
    HighestWeightQuotient.IsHighestWeight diagonalSubalgebra positiveSubalgebra
      (diagonalWeight μ) (generator μ) := by
  constructor
  · intro x
    rw [positive_eq_smul x, map_smul, smul_assoc, e_generator, smul_zero]
  · intro x
    rw [diagonal_eq_smul x, map_smul, smul_assoc, h_generator]
    change _ = (μ * x.val.val 0 0) • generator μ
    rw [smul_smul, mul_comm]

def fromGeneral (μ : ℂ) :
    HighestWeightQuotient diagonalSubalgebra positiveSubalgebra (diagonalWeight μ) →ₗ[U] Delta μ :=
  HighestWeightQuotient.lift _ _ _ (generator_isHighestWeight μ)

@[simp] theorem fromGeneral_generator (μ : ℂ) :
    fromGeneral μ (HighestWeightQuotient.generator _ _ (diagonalWeight μ)) = generator μ :=
  HighestWeightQuotient.lift_generator _ _ _ _

def toGeneral (μ : ℂ) :
    Delta μ →ₗ[U] HighestWeightQuotient diagonalSubalgebra positiveSubalgebra (diagonalWeight μ) :=
  RelationQuotient.universalMapOfScalar (relations μ)
    (v := HighestWeightQuotient.generator _ _ (diagonalWeight μ)) (by
      intro i
      fin_cases i
      · change ι e • HighestWeightQuotient.generator _ _ (diagonalWeight μ) =
          (0 : ℂ) • HighestWeightQuotient.generator _ _ (diagonalWeight μ)
        simpa only [zero_smul, eInPositive] using
          HighestWeightQuotient.positive_generator diagonalSubalgebra positiveSubalgebra
            (diagonalWeight μ) eInPositive
      · change ι h • HighestWeightQuotient.generator _ _ (diagonalWeight μ) =
          μ • HighestWeightQuotient.generator _ _ (diagonalWeight μ)
        have hh := HighestWeightQuotient.cartan_generator diagonalSubalgebra positiveSubalgebra
          (diagonalWeight μ) hInDiagonal
        rw [diagonalWeight_h] at hh
        simpa only [hInDiagonal] using hh)
@[simp] theorem toGeneral_generator (μ : ℂ) :
    toGeneral μ (generator μ) = HighestWeightQuotient.generator _ _ (diagonalWeight μ) :=
  RelationQuotient.universalMapOfScalar_generator _ _

/-- Regression bridge: the new general highest-weight quotient recovers the verified sl2 quotient. -/
def generalQuotientEquiv (μ : ℂ) :
    HighestWeightQuotient diagonalSubalgebra positiveSubalgebra (diagonalWeight μ) ≃ₗ[U] Delta μ :=
  { fromGeneral μ with
    invFun := toGeneral μ
    left_inv := by
      have hh : (toGeneral μ).comp (fromGeneral μ) = LinearMap.id := by
        apply HighestWeightQuotient.hom_ext
        simp
      exact fun q => LinearMap.congr_fun hh q
    right_inv := by
      have hh : (fromGeneral μ).comp (toGeneral μ) = LinearMap.id := by
        apply RelationQuotient.hom_ext (relations μ)
        change fromGeneral μ (toGeneral μ (generator μ)) = generator μ
        simp
      exact fun q => LinearMap.congr_fun hh q }

theorem general_generator_ne_zero (μ : ℂ) :
    HighestWeightQuotient.generator diagonalSubalgebra positiveSubalgebra (diagonalWeight μ) ≠ 0 :=
  HighestWeightQuotient.generator_ne_zero_of_model _ _ _
    (generator_isHighestWeight μ) (generator_ne_zero μ)

end Verma
end Sl2
end BGG




