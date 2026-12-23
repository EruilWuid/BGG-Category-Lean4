import BGG.Enveloping.FiltrationMultiplication
import BGG.Enveloping.FiltrationFinite
import BGG.Lie.CEFreeAction
import BGG.Lie.PolynomialKoszulDifferential
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
namespace BGG.CEPBWSymbol
open Module PBW PolynomialKoszul CEAugmentation
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}
local notation "U" => UniversalEnvelopingAlgebra R L
local notation "ι" => (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ U)

/-- PBW coordinates send a single ordered basis generator to its actual polynomial variable. -/
theorem coordinates_iota_basis (b : Basis (Fin n) R L) (i : Fin n) :
    polynomialCoordinates b (ι (b i)) = MvPolynomial.X i := by
  let w : OrderedWord n := ⟨[i], by simp [List.sortedLE_nil]⟩
  have h := polynomialCoordinates_orderedWord b w
  simpa [w, wordExponent, MvPolynomial.X] using h

/-- The full Lie generator maps to the linear polynomial determined by its basis coordinates. -/
theorem coordinates_iota (b : Basis (Fin n) R L) (v : L) :
    polynomialCoordinates b (ι v) = variableMap b v := by
  have h : (polynomialCoordinates b).toLinearMap.comp (UniversalEnvelopingAlgebra.ι R).toLinearMap = variableMap b := by
    apply b.ext
    intro i
    exact (coordinates_iota_basis b i).trans (variableMap_basis b i).symm
  exact LinearMap.congr_fun h v

/-- In degree d+1, right multiplication by a Lie generator has ordinary polynomial multiplication
as its symbol. -/
theorem top_mul_iota (b : Basis (Fin n) R L) (d : ℕ) (u : U)
    (hu : u ∈ wordFiltration b d) (v : L) :
    MvPolynomial.homogeneousComponent (d+1) (polynomialCoordinates b (u * ι v)) =
      MvPolynomial.homogeneousComponent (d+1) (polynomialCoordinates b u * variableMap b v) := by
  classical
  apply MvPolynomial.ext
  intro a
  simp only [MvPolynomial.coeff_homogeneousComponent]
  split
  · rename_i h
    rw [← coordinates_iota]
    exact polynomialCoordinates_mul_top_coefficient b hu (iota_mem_wordFiltration b v) a h.ge
  · rfl

/-- Multiplication by a variable raises the homogeneous component by exactly one. -/
theorem homogeneous_mul_X (p : MvPolynomial (Fin n) R) (d : ℕ) (i : Fin n) :
    MvPolynomial.homogeneousComponent (d+1) (p * MvPolynomial.X i) =
      MvPolynomial.homogeneousComponent d p * MvPolynomial.X i := by
  classical
  apply MvPolynomial.ext
  intro a
  simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul_X']
  by_cases hi : i ∈ a.support
  · have hle : Finsupp.single i 1 ≤ a :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    have ha := congrArg (fun s : Fin n →₀ ℕ => s.degree) (tsub_add_cancel_of_le hle)
    simp only [map_add, Finsupp.degree_single] at ha
    have he : a.degree = d + 1 ↔ (a - Finsupp.single i 1).degree = d := by omega
    simp [hi, he]
  · simp [hi]

/-- The symbol of the coefficient only needs its degree-d component. -/
theorem symbol_mul_iota (b : Basis (Fin n) R L) (d : ℕ) (u : U)
    (hu : u ∈ wordFiltration b d) (v : L) :
    MvPolynomial.homogeneousComponent (d+1) (polynomialCoordinates b (u * ι v)) =
      MvPolynomial.homogeneousComponent d (polynomialCoordinates b u) * variableMap b v := by
  rw [top_mul_iota b d u hu v]
  let p := polynomialCoordinates b u
  have h : ((MvPolynomial.homogeneousComponent (d+1)).comp (LinearMap.mulLeft R p)).comp
      (variableMap b) = (LinearMap.mulLeft R (MvPolynomial.homogeneousComponent d p)).comp
        (variableMap b) := by
    apply b.ext
    intro i
    change MvPolynomial.homogeneousComponent (d+1) (p * variableMap b (b i)) =
      MvPolynomial.homogeneousComponent d p * variableMap b (b i)
    rw [variableMap_basis, homogeneous_mul_X]
  exact LinearMap.congr_fun h v

/-- Extract the homogeneous PBW symbol only on the coefficient of a free tensor. -/
def symbolTensor (b : Basis (Fin n) R L) (d q : ℕ) :
    (U ⊗[R] (⋀[R]^q L)) →ₗ[R] MvPolynomial (Fin n) R ⊗[R] (⋀[R]^q L) :=
  TensorProduct.map ((MvPolynomial.homogeneousComponent d).comp
    (polynomialCoordinates b).toLinearMap) LinearMap.id

/-- On a free wedge generator with filtration-bounded coefficient, the leading action
boundary is the actual polynomial-linear Koszul differential on its symbol. -/
theorem symbol_freeActionBoundary (b : Basis (Fin n) R L) (d q : ℕ) (u : U)
    (hu : u ∈ wordFiltration b d) (v : Fin (q+1) → L) :
    symbolTensor b (d+1) q (freeActionBoundary q (u ⊗ₜ[R] exteriorPower.ιMulti R (q+1) v)) =
      differential b q (symbolTensor b d (q+1) (u ⊗ₜ[R] exteriorPower.ιMulti R (q+1) v)) := by
  change symbolTensor b (d+1) q (u • freeActionWedge q (exteriorPower.ιMulti R (q+1) v)) = _
  rw [freeActionWedge_ιMulti, Finset.smul_sum, map_sum]
  simp only [symbolTensor, TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.id_coe, id_eq, differential_tmul_wedge]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm u, TensorProduct.smul_tmul', smul_eq_mul, map_zsmul]
  simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply, symbol_mul_iota b d u hu]
end BGG.CEPBWSymbol
