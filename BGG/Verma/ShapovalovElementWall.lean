import BGG.Center.RootWallDivisibility
import BGG.Verma.RootWallHalfspaceDensity
import BGG.Verma.ShapovalovElementLift

/-! Vanishing on a root wall implies divisibility by its actual affine Cartan equation.
The proof uses the transversal polynomial family, independently of the
Shapovalov determinant formula. -/
noncomputable section
namespace BGG.Verma

/-- Polynomial vanishing on an affine wall gives its defining factor, using a transversal. -/
theorem affine_wall_dvd_of_vanish {K σ : Type*} [Field K] [Infinite K]
    (p q : MvPolynomial σ K) (ω : σ → K)
    (hproj : ∀ x : σ → K, MvPolynomial.aeval
      (fun i => x i - MvPolynomial.aeval x q * ω i) q = 0)
    (hp : ∀ x : σ → K, MvPolynomial.aeval x q = 0 → MvPolynomial.aeval x p = 0) :
    q ∣ p := by
  have hzero : (Center.affineTransversal q ω p).coeff 0 = 0 := by
    apply MvPolynomial.funext
    intro x
    have he := Center.affineTransversal_eval q p ω x 0
    simp only [Polynomial.eval₂_at_zero, zero_mul, add_zero] at he
    have hz : MvPolynomial.aeval x ((Center.affineTransversal q ω p).coeff 0) = 0 :=
      he.trans (hp _ (hproj x))
    simpa only [MvPolynomial.aeval_eq_eval, map_zero] using hz
  have hd : Polynomial.X ∣ Center.affineTransversal q ω p := Polynomial.X_dvd_iff.mpr hzero
  have he := map_dvd (Polynomial.evalRingHom q) hd
  change Polynomial.eval q Polynomial.X ∣ Polynomial.eval q (Center.affineTransversal q ω p) at he
  simpa only [Polynomial.eval_X, Center.affineTransversal_recover] using he

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The genuine shifted-root equation divides every polynomial vanishing at all weights on its wall. -/
theorem rootWallPolynomial_dvd_of_vanish (p : MvPolynomial Δ.support K) (a : H.root) (r : ℕ)
    (hp : ∀ lam : H →ₗ[K] K,
      (lam + Center.rho H Δ) ((rootSystem H).coroot a) = (r : K) →
      MvPolynomial.aeval (Center.weightCoordinates H Δ lam) p = 0) :
    Center.rootWallPolynomial H Δ a r ∣ p := by
  classical
  obtain ⟨ω,hω⟩ := Module.Projective.exists_dual_eq_one K ((rootSystem H).flip.ne_zero a)
  change ω ((rootSystem H).coroot a) = 1 at hω
  let q := Center.rootWallPolynomial H Δ a r
  let ωc := Center.weightCoordinates H Δ ω
  apply affine_wall_dvd_of_vanish p q ωc
  · intro x
    let μ := weightOfCoordinates H Δ x
    have hμ : Center.weightCoordinates H Δ μ = x := weightCoordinates_weightOfCoordinates H Δ x
    have hc : Center.weightCoordinates H Δ (μ - MvPolynomial.aeval x q • ω) =
        (fun i => x i - MvPolynomial.aeval x q * ωc i) := by
      funext i
      change μ (Center.cartanBasis H Δ i) - MvPolynomial.aeval x q * ω (Center.cartanBasis H Δ i) = _
      rw [show μ (Center.cartanBasis H Δ i) = x i from congrFun hμ i]
      rfl
    rw [← hc, Center.eval_rootWallPolynomial]
    have hq : MvPolynomial.aeval x q = (μ + Center.rho H Δ) ((rootSystem H).coroot a) - (r : K) := by
      rw [← hμ]
      exact Center.eval_rootWallPolynomial H Δ μ a r
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hω, mul_one]
    rw [hq]
    simp only [LinearMap.add_apply]
    ring
  · intro x hx
    let μ := weightOfCoordinates H Δ x
    have hμ : Center.weightCoordinates H Δ μ = x := weightCoordinates_weightOfCoordinates H Δ x
    rw [← hμ] at hx ⊢
    exact hp μ (sub_eq_zero.mp ((Center.eval_rootWallPolynomial H Δ μ a r).symm.trans hx))

/-- It suffices to check the deep integral half-space used by the Shapovalov construction. -/
theorem rootWallPolynomial_dvd_of_halfspace (p : MvPolynomial Δ.support K)
    (a b : H.root) (ha : Δ.IsPos a) (hb : Δ.IsPos b) (hab : a ≠ b)
    (r N : ℕ)
    (hp : ∀ lam : H →ₗ[K] K, Center.IntegralWeight H Δ lam →
      (lam + Center.rho H Δ) ((rootSystem H).coroot a) = (r : K) →
      (∃ q : ℕ, N ≤ q ∧ (lam + Center.rho H Δ) ((rootSystem H).coroot b) = -(q : K)) →
      MvPolynomial.aeval (Center.weightCoordinates H Δ lam) p = 0) :
    Center.rootWallPolynomial H Δ a r ∣ p := by
  apply rootWallPolynomial_dvd_of_vanish H Δ p a r
  intro lam hlam
  apply polynomial_zero_on_root_wall_halfspace H Δ p a b ha hb hab (r : ℤ) N
    (fun μ hμ hw hq => hp μ hμ (by simpa using hw) hq) lam
  simpa using hlam

/-- In linearly independent negative coordinates, vanishing on the construction half-space
is actual membership in the principal lower-Borel root-wall ideal. -/
theorem polynomialFamilyLowerBorel_rootWall_factor {ι : Type*} [Fintype ι]
    (u : ι → UniversalEnvelopingAlgebra K (nNeg H Δ)) (hu : LinearIndependent K u)
    (p : ι → MvPolynomial Δ.support K)
    (a b : H.root) (ha : Δ.IsPos a) (hb : Δ.IsPos b) (hab : a ≠ b) (r N : ℕ)
    (hv : ∀ lam : H →ₗ[K] K, Center.IntegralWeight H Δ lam →
      (lam + Center.rho H Δ) ((rootSystem H).coroot a) = (r : K) →
      (∃ q : ℕ, N ≤ q ∧ (lam + Center.rho H Δ) ((rootSystem H).coroot b) = -(q : K)) →
      PBW.envelopingMap (bNeg H Δ).incl (polynomialFamilyLowerBorel H Δ Finset.univ u p) •
        generator H Δ lam = 0) :
    ∃ theta : UniversalEnvelopingAlgebra K (bNeg H Δ),
      polynomialFamilyLowerBorel H Δ Finset.univ u p = theta *
        PBW.envelopingMap (cartanToLowerBorel H Δ)
          (Center.cartanPolynomialInverse H Δ (Center.rootWallPolynomial H Δ a r)) := by
  classical
  apply polynomialFamilyLowerBorel_right_factor H Δ Finset.univ u p
  intro i hi
  apply rootWallPolynomial_dvd_of_halfspace H Δ (p i) a b ha hb hab r N
  intro lam hlam hw hq
  have he := polynomialFamilyLowerBorel_specialize H Δ Finset.univ u p lam
  rw [hv lam hlam hw hq, map_zero] at he
  have hc := Fintype.linearIndependent_iff.mp hu _ he.symm i
  have hcoord : Center.weightCoordinates H Δ lam =
      (fun j => lam ((generatorBasis H Δ).h' j)) := by
    funext j
    exact congrArg lam (Center.cartanBasis_apply H Δ j)
  rw [hcoord]
  exact hc

/-- The Cartan lift of the wall polynomial is exactly the book's affine coroot generator. -/
theorem lowerBorel_rootWall_generator (a : H.root) (r : ℕ) :
    PBW.envelopingMap (cartanToLowerBorel H Δ)
      (Center.cartanPolynomialInverse H Δ (Center.rootWallPolynomial H Δ a r)) =
    UniversalEnvelopingAlgebra.ι K (cartanToLowerBorel H Δ ((rootSystem H).coroot a)) +
      algebraMap K (UniversalEnvelopingAlgebra K (bNeg H Δ))
        (Center.rho H Δ ((rootSystem H).coroot a) - (r : K)) := by
  simp only [Center.rootWallPolynomial, Center.affineCartanPolynomial, map_add,
    Center.cartanPolynomialInverse_generator, PBW.envelopingMap_iota]
  congr 1
  rw [show MvPolynomial.C (Center.rho H Δ ((rootSystem H).coroot a) - (r : K)) =
    algebraMap K (MvPolynomial Δ.support K)
      (Center.rho H Δ ((rootSystem H).coroot a) - (r : K)) from rfl,
    AlgHom.commutes, AlgHom.commutes]

end BGG.Verma




