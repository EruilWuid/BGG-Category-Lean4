import BGG.Center.RootWallMatrixOrder
import BGG.Center.RootWallPolynomial
import BGG.Center.ShapovalovDeterminantDegree
import BGG.Verma.RootWallGramKernel

/-! Root-wall multiplicities in the actual Shapovalov determinant, via transversal polynomial families. -/
noncomputable section
namespace BGG.Center
open Module

section Polynomial
variable {K σ : Type*} [Field K]
local notation "P" => MvPolynomial σ K

/-- The polynomial family starts at the affine-wall projection and moves along a fixed transversal. -/
def affineTransversal (q : P) (ω : σ → K) : P →ₐ[K] Polynomial P :=
  MvPolynomial.aeval (fun i => Polynomial.C (MvPolynomial.X i - q * MvPolynomial.C (ω i)) +
    Polynomial.X * Polynomial.C (MvPolynomial.C (ω i)))

/-- Specialization of the family is the actual affine-linear path in coordinate space. -/
theorem affineTransversal_eval (q p : P) (ω x : σ → K) (t : K) :
    Polynomial.eval₂ (MvPolynomial.aeval x).toRingHom t (affineTransversal q ω p) =
      MvPolynomial.aeval (fun i => x i - MvPolynomial.aeval x q * ω i + t * ω i) p := by
  have he : (Polynomial.eval₂RingHom (MvPolynomial.aeval x).toRingHom t).comp
      (affineTransversal q ω).toRingHom =
      (MvPolynomial.aeval (fun i => x i - MvPolynomial.aeval x q * ω i + t * ω i)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [affineTransversal]
    · intro i
      simp [affineTransversal]
      ring
  exact DFunLike.congr_fun he p

/-- Substituting the original wall polynomial for the path parameter restores the original polynomial. -/
theorem affineTransversal_recover (q p : P) (ω : σ → K) :
    Polynomial.eval q (affineTransversal q ω p) = p := by
  have he : (Polynomial.evalRingHom q).comp (affineTransversal q ω).toRingHom = RingHom.id P := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [affineTransversal]
    · intro i
      change Polynomial.eval q ((affineTransversal q ω) (MvPolynomial.X i)) = MvPolynomial.X i
      rw [affineTransversal, MvPolynomial.aeval_X]
      rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_C]
      ring
  exact DFunLike.congr_fun he p

/-- A uniform kernel-dimension bound along an affine wall gives the specified power dividing the determinant. -/
theorem affine_wall_pow_dvd_det {I : Type*} [Fintype I] [DecidableEq I] [Infinite K]
    (A : Matrix I I P) (q : P) (ω : σ → K) (k : ℕ)
    (hq : ∀ x : σ → K,
      MvPolynomial.aeval (fun i => x i - MvPolynomial.aeval x q * ω i) q = 0)
    (hk : ∀ x : σ → K, MvPolynomial.aeval x q = 0 →
      k ≤ finrank K (A.map (MvPolynomial.aeval x)).mulVecLin.ker) :
    q ^ k ∣ A.det := by
  classical
  let B := A.map (affineTransversal q ω)
  have hdiv (x : σ → K) : (Polynomial.X : Polynomial K) ^ k ∣
      (B.map (Polynomial.map (MvPolynomial.aeval x).toRingHom)).det := by
    apply X_pow_dvd_det_of_le_kernel
    have he : (B.map (Polynomial.map (MvPolynomial.aeval x).toRingHom)).map (Polynomial.eval 0) =
        A.map (MvPolynomial.aeval (fun i => x i - MvPolynomial.aeval x q * ω i)) := by
      ext i j
      change Polynomial.eval 0 ((affineTransversal q ω (A i j)).map (MvPolynomial.aeval x).toRingHom) = _
      rw [Polynomial.eval_map,affineTransversal_eval]
      simp only [zero_mul,add_zero]
      rfl
    rw [he]
    exact hk _ (hq x)
  have hpoly : (Polynomial.X : Polynomial P) ^ k ∣ B.det := by
    rw [Polynomial.X_pow_dvd_iff]
    intro j hj
    apply MvPolynomial.funext
    intro x
    have hz := Polynomial.X_pow_dvd_iff.mp (hdiv x) j hj
    have he : (B.map (Polynomial.map (MvPolynomial.aeval x).toRingHom)).det =
        B.det.map (MvPolynomial.aeval x).toRingHom :=
      by
        change ((Polynomial.mapRingHom (MvPolynomial.aeval x).toRingHom).mapMatrix B).det =
          (Polynomial.mapRingHom (MvPolynomial.aeval x).toRingHom) B.det
        exact (RingHom.map_det (Polynomial.mapRingHom (MvPolynomial.aeval x).toRingHom) B).symm
    rw [he,Polynomial.coeff_map] at hz
    change MvPolynomial.aeval x (B.det.coeff j) = 0 at hz
    simpa only [MvPolynomial.aeval_eq_eval,map_zero] using hz
  have hd := map_dvd (Polynomial.evalRingHom q) hpoly
  have he : Polynomial.eval q B.det = A.det := by
    change (Polynomial.evalRingHom q) B.det = A.det
    rw [RingHom.map_det]
    congr 1
    ext i j : 1
    exact affineTransversal_recover q (A i j) ω
  change Polynomial.eval q (Polynomial.X ^ k) ∣ Polynomial.eval q B.det at hd
  rwa [Polynomial.eval_pow,Polynomial.eval_X,he] at hd

end Polynomial

open LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.lieRingModule Verma.lieModule

/-- Entrywise actual Cartan polynomial evaluation recovers the finite Verma Gram matrix. -/
theorem polynomialShapovalovMatrix_specialize (μ ν : H →ₗ[K] K) :
    ((Verma.shapovalovMatrix H Δ ν).map (cartanPolynomial H Δ)).map
      (MvPolynomial.aeval (weightCoordinates H Δ μ)) = Verma.weightShapovalovMatrix H Δ μ ν := by
  have hc : weightCoordinates H Δ μ = (fun i => μ ((generatorBasis H Δ).h' i)) := by
    funext i
    exact congrArg μ (cartanBasis_apply H Δ i)
  ext i j
  change MvPolynomial.aeval (weightCoordinates H Δ μ)
    (cartanPolynomial H Δ (Verma.shapovalovMatrix H Δ ν i j)) = _
  rw [hc,eval_cartanPolynomial]
  exact congrArg (fun M => M i j) (Verma.shapovalovMatrix_specialize H Δ μ ν)

/-- The actual root-wall factor divides the actual determinant to the full shifted partition multiplicity. -/
theorem rootWallPolynomial_pow_dvd_shapovalovDeterminant (ν : H →ₗ[K] K)
    (a : H.root) (ha : Δ.IsPos a) (r : ℕ) (hr : 0 < r) :
    rootWallPolynomial H Δ a r ^ Verma.negativePartition H Δ (ν + (r : K) • (rootSystem H).root a) ∣
      cartanPolynomial H Δ (Verma.shapovalovDeterminant H Δ ν) := by
  classical
  obtain ⟨ω,hω⟩ := Module.Projective.exists_dual_eq_one K ((rootSystem H).flip.ne_zero a)
  change ω ((rootSystem H).coroot a) = 1 at hω
  let q := rootWallPolynomial H Δ a r
  let ωc := weightCoordinates H Δ ω
  have hproj (x : Δ.support → K) :
      MvPolynomial.aeval (fun i => x i - MvPolynomial.aeval x q * ωc i) q = 0 := by
    let μ := Verma.weightOfCoordinates H Δ x
    have hμ : weightCoordinates H Δ μ = x := Verma.weightCoordinates_weightOfCoordinates H Δ x
    have hc : weightCoordinates H Δ (μ - MvPolynomial.aeval x q • ω) =
        (fun i => x i - MvPolynomial.aeval x q * ωc i) := by
      funext i
      change μ (cartanBasis H Δ i) - MvPolynomial.aeval x q * ω (cartanBasis H Δ i) = _
      rw [show μ (cartanBasis H Δ i) = x i from congrFun hμ i]
      rfl
    rw [← hc,eval_rootWallPolynomial]
    have hq : MvPolynomial.aeval x q = (μ + rho H Δ) ((rootSystem H).coroot a) - (r : K) := by
      rw [← hμ]
      exact eval_rootWallPolynomial H Δ μ a r
    simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hω,mul_one]
    rw [hq]
    simp only [LinearMap.add_apply]
    ring
  rw [shapovalovDeterminant_polynomial]
  apply affine_wall_pow_dvd_det _ q ωc _ hproj
  intro x hx
  let μ := Verma.weightOfCoordinates H Δ x
  have hμ : weightCoordinates H Δ μ = x := Verma.weightCoordinates_weightOfCoordinates H Δ x
  have hw : (μ + rho H Δ) ((rootSystem H).coroot a) = (r : K) := by
    apply sub_eq_zero.mp
    rw [← eval_rootWallPolynomial, hμ]
    exact hx
  rw [← hμ,polynomialShapovalovMatrix_specialize]
  exact Verma.root_wall_gram_kernel_lower_bound H Δ μ ν a ha r hr hw

end BGG.Center






