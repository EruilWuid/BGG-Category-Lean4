import BGG.Center.FilteredProjection
import BGG.Center.InvariantSeparation
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! Actual affine Cartan factors occurring in the Shapovalov determinant formula. -/
noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular MvPolynomial
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- A Cartan vector, viewed as a linear coordinate polynomial, plus a scalar. -/
def affineCartanPolynomial (h : H) (c : K) : MvPolynomial Δ.support K :=
  cartanPolynomialGenerator H Δ h + C c

/-- Specialization of an actual affine Cartan polynomial. -/
theorem eval_affineCartanPolynomial (μ : H →ₗ[K] K) (h : H) (c : K) :
    aeval (weightCoordinates H Δ μ) (affineCartanPolynomial H Δ h c) = μ h + c := by
  rw [affineCartanPolynomial, map_add, eval_cartanPolynomialGenerator, aeval_C]
  simp

/-- A nonzero linear Cartan part makes the affine polynomial have degree exactly one. -/
theorem affineCartanPolynomial_totalDegree (h : H) (hh : h ≠ 0) (c : K) :
    (affineCartanPolynomial H Δ h c).totalDegree = 1 := by
  have hle : (affineCartanPolynomial H Δ h c).totalDegree ≤ 1 := by
    exact (totalDegree_add _ _).trans (max_le (cartanPolynomialGenerator_degree H Δ h) (by simp))
  have hne : (affineCartanPolynomial H Δ h c).totalDegree ≠ 0 := by
    intro hz
    obtain ⟨d,hd⟩ : ∃ d : K, affineCartanPolynomial H Δ h c = C d :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.mp hz⟩
    have hc : c = d := by
      have he := congrArg (aeval (weightCoordinates H Δ (0 : H →ₗ[K] K))) hd
      simpa [eval_affineCartanPolynomial] using he
    apply hh
    apply (cartanBasis H Δ).repr.injective
    ext i
    have he := congrArg (aeval (weightCoordinates H Δ ((cartanBasis H Δ).coord i))) hd
    rw [eval_affineCartanPolynomial, aeval_C, ← hc] at he
    have hi : ((cartanBasis H Δ).coord i) h = 0 := by simpa using he
    simpa only [Basis.coord_apply, map_zero, Finsupp.zero_apply] using hi
  omega

/-- These affine linear Cartan polynomials are irreducible over the ground field. -/
theorem affineCartanPolynomial_irreducible (h : H) (hh : h ≠ 0) (c : K) :
    Irreducible (affineCartanPolynomial H Δ h c) := by
  apply irreducible_of_totalDegree_eq_one (affineCartanPolynomial_totalDegree H Δ h hh c)
  intro x hx
  by_cases hx0 : x = 0
  · have hp : affineCartanPolynomial H Δ h c = 0 := by
      ext m
      simpa [hx0] using hx m
    have hd := affineCartanPolynomial_totalDegree H Δ h hh c
    simp only [hp, totalDegree_zero] at hd
    exact (Nat.zero_ne_one hd).elim
  · exact isUnit_iff_ne_zero.mpr hx0

/-- The actual shifted root-wall factor in Cartan polynomial coordinates. -/
def rootWallPolynomial (a : H.root) (r : ℕ) : MvPolynomial Δ.support K :=
  affineCartanPolynomial H Δ ((rootSystem H).coroot a)
    (rho H Δ ((rootSystem H).coroot a) - (r : K))

/-- Specialization is precisely the shifted coroot wall equation. -/
theorem eval_rootWallPolynomial (μ : H →ₗ[K] K) (a : H.root) (r : ℕ) :
    aeval (weightCoordinates H Δ μ) (rootWallPolynomial H Δ a r) =
      (μ + rho H Δ) ((rootSystem H).coroot a) - (r : K) := by
  rw [rootWallPolynomial, eval_affineCartanPolynomial]
  simp only [LinearMap.add_apply]
  ring

/-- The actual root-wall polynomial has degree one. -/
theorem rootWallPolynomial_totalDegree (a : H.root) (r : ℕ) :
    (rootWallPolynomial H Δ a r).totalDegree = 1 :=
  affineCartanPolynomial_totalDegree H Δ _ ((rootSystem H).flip.ne_zero a) _

/-- Every actual root-wall factor is irreducible. -/
theorem rootWallPolynomial_irreducible (a : H.root) (r : ℕ) :
    Irreducible (rootWallPolynomial H Δ a r) :=
  affineCartanPolynomial_irreducible H Δ _ ((rootSystem H).flip.ne_zero a) _

end BGG.Center
