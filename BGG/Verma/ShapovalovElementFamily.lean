import BGG.Verma.ShapovalovElementReflectionFamily
import BGG.Verma.RootWallHalfspaceDensity
import BGG.Verma.RootEmbeddingDensity

/-! Finite polynomial families, actual highest vectors, and root-wall extension. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] lieRingModule lieModule
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "P" => MvPolynomial Δ.support K
local notation "W" => OrderedWord (finrank K (nNeg H Δ))

/-- Evaluate a finite polynomial family inside its actual negative-root weight fiber. -/
def negativeFamily (ν : H →ₗ[K] K) (p : RaisingWords H Δ ν → P) (lam : H →ₗ[K] K) : UN :=
  ∑ w, MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p w) •
    orderedMonomialBasis (negativeRootBasis H Δ) w.val

/-- The family is homogeneous at every highest weight, including away from the root wall. -/
theorem negativeFamily_mem (ν : H →ₗ[K] K) (p : RaisingWords H Δ ν → P) (lam : H →ₗ[K] K) :
    negativeFamily H Δ ν p lam ∈ negativeWeightFiber H Δ ν := by
  apply Submodule.sum_mem
  intro w hw
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w.val,w.property,rfl⟩)

/-- The same coefficients define exactly the genuine Verma weight vector. -/
theorem negativeFamily_eq_pbwInput (ν : H →ₗ[K] K) (p : RaisingWords H Δ ν → P) (lam : H →ₗ[K] K) :
    negativeFamily H Δ ν p lam = pbwEquiv H Δ lam
      (raisingInput H Δ lam ν (fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p w))) := by
  rw [raisingInput_sum, map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [map_smul]
  congr 1
  exact (LinearEquiv.apply_symm_apply (pbwEquiv H Δ lam) _).symm

/-- A linear coordinate of a family is one explicit Cartan polynomial. -/
def familyCoordinatePolynomial (ν : H →ₗ[K] K) (p : RaisingWords H Δ ν → P)
    (ell : UN →ₗ[K] K) : P :=
  ∑ w, p w * MvPolynomial.C (ell (orderedMonomialBasis (negativeRootBasis H Δ) w.val))

/-- Coordinate polynomials specialize exactly, including coordinates outside the target fiber. -/
theorem familyCoordinatePolynomial_eval (ν : H →ₗ[K] K) (p : RaisingWords H Δ ν → P)
    (ell : UN →ₗ[K] K) (lam : H →ₗ[K] K) :
    MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (familyCoordinatePolynomial H Δ ν p ell) =
      ell (negativeFamily H Δ ν p lam) := by
  simp only [familyCoordinatePolynomial, negativeFamily, map_sum, map_mul,
    MvPolynomial.aeval_C, map_smul, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]

/-- The finite raising equations extend from any deep integral halfspace to the whole root wall. -/
theorem negativeFamily_raising_extend (ν : H →ₗ[K] K) (p : RaisingWords H Δ ν → P)
    (γ α : H.root) (hγ : Δ.IsPos γ) (hα : Δ.IsPos α) (hne : γ ≠ α) (r : ℤ) (N : ℕ)
    (hp : ∀ lam : H →ₗ[K] K, Center.IntegralWeight H Δ lam →
      (lam+Center.rho H Δ) ((rootSystem H).coroot γ) = (r : K) →
      (∃ q : ℕ, N ≤ q ∧ (lam+Center.rho H Δ) ((rootSystem H).coroot α) = -(q : K)) →
      ((raisingMatrix H Δ ν).map (MvPolynomial.aeval (Center.weightCoordinates H Δ lam))).mulVec
        (fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p w)) = 0)
    (lam : H →ₗ[K] K) (hlam : (lam+Center.rho H Δ) ((rootSystem H).coroot γ) = (r : K)) :
    ((raisingMatrix H Δ ν).map (MvPolynomial.aeval (Center.weightCoordinates H Δ lam))).mulVec
      (fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p w)) = 0 := by
  funext t
  have he (μ : H →ₗ[K] K) : MvPolynomial.aeval (Center.weightCoordinates H Δ μ)
      (∑ w, raisingMatrix H Δ ν t w * p w) =
      (((raisingMatrix H Δ ν).map (MvPolynomial.aeval (Center.weightCoordinates H Δ μ))).mulVec
        (fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ μ) (p w))) t := by
    simp only [map_sum, map_mul, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [← he]
  exact polynomial_zero_on_root_wall_halfspace H Δ _ γ α hγ hα hne r N
    (fun μ hμ hwall hhalf => by rw [he, hp μ hμ hwall hhalf]; rfl) lam hlam

/-- A precise PBW normalization bound also extends from the halfspace to the whole wall. -/
theorem negativeFamily_normalization_extend (ν : H →ₗ[K] K) (p : RaisingWords H Δ ν → P)
    (M : UN) (d : ℕ) (γ α : H.root) (hγ : Δ.IsPos γ) (hα : Δ.IsPos α)
    (hne : γ ≠ α) (r : ℤ) (N : ℕ)
    (hp : ∀ lam : H →ₗ[K] K, Center.IntegralWeight H Δ lam →
      (lam+Center.rho H Δ) ((rootSystem H).coroot γ) = (r : K) →
      (∃ q : ℕ, N ≤ q ∧ (lam+Center.rho H Δ) ((rootSystem H).coroot α) = -(q : K)) →
      negativeFamily H Δ ν p lam-M ∈ wordFiltration (negativeRootBasis H Δ) d)
    (lam : H →ₗ[K] K) (hlam : (lam+Center.rho H Δ) ((rootSystem H).coroot γ) = (r : K)) :
    negativeFamily H Δ ν p lam-M ∈ wordFiltration (negativeRootBasis H Δ) d := by
  rw [mem_wordFiltration_iff]
  intro w hw
  let ell : UN →ₗ[K] K := (Finsupp.lapply w).comp (coordinates (negativeRootBasis H Δ))
  have he (μ : H →ₗ[K] K) : MvPolynomial.aeval (Center.weightCoordinates H Δ μ)
      (familyCoordinatePolynomial H Δ ν p ell-MvPolynomial.C (ell M)) =
      coordinates (negativeRootBasis H Δ) (negativeFamily H Δ ν p μ-M) w := by
    rw [map_sub, familyCoordinatePolynomial_eval, MvPolynomial.aeval_C]
    exact (map_sub ell _ _).symm
  rw [← he]
  exact polynomial_zero_on_root_wall_halfspace H Δ _ γ α hγ hα hne r N
    (fun μ hμ hwall hhalf => by
      rw [he]
      exact (mem_wordFiltration_iff _ _ _).mp (hp μ hμ hwall hhalf) w hw) lam hlam


/-- A normalized wall family supplies the actual nonzero Verma morphism used at the next root. -/
theorem exists_hom_of_normalized_family (ν : H →ₗ[K] K)
    (p : RaisingWords H Δ ν → P) (lam : H →ₗ[K] K)
    (hp : ((raisingMatrix H Δ ν).map (MvPolynomial.aeval (Center.weightCoordinates H Δ lam))).mulVec
      (fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p w)) = 0)
    (v : List (nNeg H Δ)) (hv : ∀ x ∈ v, x ≠ 0) (hl : 0 < v.length)
    (hn : negativeFamily H Δ ν p lam-generatorWord v ∈ wordFiltration (negativeRootBasis H Δ) (v.length-1)) :
    ∃ f : Space H Δ (lam+ν) →ₗ[U] Space H Δ lam,
      f ≠ 0 ∧ pbwEquiv H Δ lam (f (generator H Δ (lam+ν))) = negativeFamily H Δ ν p lam := by
  let c := fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p w)
  let v' := raisingInput H Δ lam ν c
  have hc : ∀ i : Δ.support, UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i) •
      (v' : Space H Δ lam) = 0 := by
    apply (raisingMatrix_kernel_iff H Δ lam ν c).mp
    have hcoord : Center.weightCoordinates H Δ lam = (fun j => lam ((generatorBasis H Δ).h' j)) := by
      funext j
      exact congrArg lam (Center.cartanBasis_apply H Δ j)
    simpa only [hcoord, c] using hp
  have hh := isHighestWeight_of_simple_raising H Δ lam (lam+ν) v' hc
  let f := HighestWeightQuotient.lift H (nPos H Δ) (lam+ν) hh
  have he : pbwEquiv H Δ lam (f (generator H Δ (lam+ν))) = negativeFamily H Δ ν p lam := by
    rw [HighestWeightQuotient.lift_generator]
    exact (negativeFamily_eq_pbwInput H Δ ν p lam).symm
  refine ⟨f,?_,he⟩
  intro hz
  have hn0 := normalized_generatorWord_ne_zero (negativeRootBasis H Δ) v hv hl _ hn
  exact hn0 (by rw [← he,hz,LinearMap.zero_apply,map_zero])

/-- Every actual simple-root power has the required negative weight, independently of the highest weight. -/
theorem negativeSimple_pow_mem_fiber (i : Δ.support) (r : ℕ) :
    (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))^r ∈
      negativeWeightFiber H Δ (-((r : K) • (generatorBasis H Δ).baseSupp i)) := by
  rw [← pbwEquiv_lowerVector H Δ (0 : H →ₗ[K] K) i r]
  apply pbwEquiv_mem_negativeWeightFiber
  rw [LieModule.mem_weightSpace]
  intro h
  change UniversalEnvelopingAlgebra.ι K (h : L) • Center.lowerVector H Δ 0 i r = _
  have hh := Center.lowerVector_weight H Δ 0 i r h
  change UniversalEnvelopingAlgebra.ι K (h : L) • Center.lowerVector H Δ 0 i r = _ at hh
  simpa only [LinearMap.zero_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    zero_add, zero_sub, smul_eq_mul] using hh

/-- The simple-root initial family consists of the constant coefficients of the genuine power. -/
def simpleRootCoefficientFamily (i : Δ.support) (r : ℕ) :
    RaisingWords H Δ (-((r : K) • (generatorBasis H Δ).baseSupp i)) → P := fun w =>
  MvPolynomial.C (negativeCoefficient H Δ w.val
    ((UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))^r))

/-- The initial family evaluates to the actual power at every highest weight. -/
theorem simpleRootCoefficientFamily_specialize (i : Δ.support) (r : ℕ) (lam : H →ₗ[K] K) :
    negativeFamily H Δ _ (simpleRootCoefficientFamily H Δ i r) lam =
      (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))^r := by
  simp only [negativeFamily, simpleRootCoefficientFamily, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]
  exact negativeWeightFiber_sum H Δ _ (negativeSimple_pow_mem_fiber H Δ i r)

/-- On a simple root wall the initial family satisfies all genuine raising equations. -/
theorem simpleRootCoefficientFamily_raising (i : Δ.support) (r : ℕ) (hr : 0 < r)
    (lam : H →ₗ[K] K) (hlam : lam ((generatorBasis H Δ).h' i)+1 = (r : K)) :
    ((raisingMatrix H Δ (-((r : K) • (generatorBasis H Δ).baseSupp i))).map
      (MvPolynomial.aeval (Center.weightCoordinates H Δ lam))).mulVec
      (fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (simpleRootCoefficientFamily H Δ i r w)) = 0 := by
  let ν := -((r : K) • (generatorBasis H Δ).baseSupp i)
  let c := fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (simpleRootCoefficientFamily H Δ i r w)
  have hr' : r = (r-1)+1 := by omega
  have hl : lam ((generatorBasis H Δ).h' i) = ((r-1 : ℕ) : K) := by
    rw [hr',Nat.cast_add,Nat.cast_one] at hlam
    exact add_right_cancel hlam
  have he : (raisingInput H Δ lam ν c : Space H Δ lam) = Center.lowerVector H Δ lam i r := by
    apply (pbwEquiv H Δ lam).injective
    rw [pbwEquiv_lowerVector]
    exact (negativeFamily_eq_pbwInput H Δ ν (simpleRootCoefficientFamily H Δ i r) lam).symm.trans
      (simpleRootCoefficientFamily_specialize H Δ i r lam)
  have hp := Center.lowerVector_isHighestWeight H Δ lam i (r-1) hl
  have hc (j : Δ.support) : UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e j) •
      (raisingInput H Δ lam ν c : Space H Δ lam) = 0 := by
    rw [he,hr']
    exact hp.1 ⟨_,LieSubalgebra.subset_lieSpan ⟨j,rfl⟩⟩
  have hk := (raisingMatrix_kernel_iff H Δ lam ν c).mpr hc
  have hcoord : Center.weightCoordinates H Δ lam = (fun j => lam ((generatorBasis H Δ).h' j)) := by
    funext j
    exact congrArg lam (Center.cartanBasis_apply H Δ j)
  simpa only [hcoord, c, ν] using hk

end BGG.Verma

