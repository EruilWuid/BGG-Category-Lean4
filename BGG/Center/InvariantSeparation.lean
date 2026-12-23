import BGG.Center.CartanCoordinates

noncomputable section
set_option maxHeartbeats 800000
namespace BGG.Center
open MvPolynomial

/-- A finite orbit can be separated from a point by a polynomial. -/
theorem exists_polynomial_zero_one {K σ X G : Type*} [Field K] [Group G]
    [Fintype G] [MulAction G X] (c : X → σ → K) (hc : Function.Injective c)
    (x y : X) (hxy : ∀ g : G, g • y ≠ x) :
    ∃ q : MvPolynomial σ K, aeval (c x) q = 0 ∧
      ∀ g : G, aeval (c (g • y)) q = 1 := by
  classical
  have hn (g : G) : ∃ i, c x i ≠ c (g • y) i := by
    by_contra! h
    exact hxy g (hc (funext h).symm)
  choose i hi using hn
  let f (g : G) : MvPolynomial σ K :=
    C ((c x (i g) - c (g • y) (i g))⁻¹) * (MvPolynomial.X (i g) - C (c (g • y) (i g)))
  have hfx (g : G) : aeval (c x) (f g) = 1 := by
    simp [f, sub_ne_zero.mpr (hi g)]
  have hfg (g : G) : aeval (c (g • y)) (f g) = 0 := by simp [f]
  refine ⟨1 - ∏ g, f g, ?_, ?_⟩
  · simp only [map_sub, map_one, map_prod, hfx, Finset.prod_const_one, sub_self]
  · intro g
    have hz : ∏ a : G, aeval (c (g • y)) (f a) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ g) (hfg g)
    simp only [map_sub, map_one, map_prod, hz, sub_zero]

/-- Polynomial pullbacks for a finite group action produce enough invariants
to separate its point orbits. No averaging or characteristic restriction is needed. -/
theorem orbit_eq_of_invariant_polynomials {K σ X G : Type*} [Field K] [Group G]
    [Fintype G] [MulAction G X] (c : X → σ → K) (hc : Function.Injective c)
    (pull : G → MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (heval : ∀ (g : G) (z : X) (p : MvPolynomial σ K),
      aeval (c z) (pull g p) = aeval (c (g • z)) p)
    (x y : X)
    (heq : ∀ p : MvPolynomial σ K,
      (∀ (g : G) (z : X), aeval (c (g • z)) p = aeval (c z) p) →
      aeval (c x) p = aeval (c y) p) : ∃ g : G, g • y = x := by
  classical
  by_contra! hxy
  obtain ⟨q, hqx, hqy⟩ := exists_polynomial_zero_one c hc x y hxy
  let p : MvPolynomial σ K := ∏ g : G, pull g q
  have hp (z : X) : aeval (c z) p = ∏ g : G, aeval (c (g • z)) q := by
    simp [p, map_prod, heval]
  have hinv (h : G) (z : X) : aeval (c (h • z)) p = aeval (c z) p := by
    simp only [hp, ← mul_smul]
    exact Fintype.prod_equiv (Equiv.mulRight h) _ _ (fun g => rfl)
  have hpx : aeval (c x) p = 0 := by
    rw [hp]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simpa using hqx)
  have hpy : aeval (c y) p = 1 := by simp [hp, hqy]
  exact zero_ne_one (hpx.symm.trans ((heq p hinv).trans hpy))




open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Simple-coroot coordinates of a Cartan weight. -/
def weightCoordinates (μ : H →ₗ[K] K) : Δ.support → K :=
  fun i => μ (cartanBasis H Δ i)

theorem weightCoordinates_injective : Function.Injective (weightCoordinates H Δ) := by
  intro μ ν he
  apply (cartanBasis H Δ).ext
  exact congrFun he

theorem eval_cartanPolynomialGenerator (μ : H →ₗ[K] K) (h : H) :
    aeval (weightCoordinates H Δ μ) (cartanPolynomialGenerator H Δ h) = μ h := by
  have he : (aeval (weightCoordinates H Δ μ)).toLinearMap.comp
      (cartanPolynomialGenerator H Δ) = μ := by
    apply (cartanBasis H Δ).ext
    intro i
    change aeval (weightCoordinates H Δ μ)
      ((cartanBasis H Δ).constr K MvPolynomial.X (cartanBasis H Δ i)) = _
    rw [Module.Basis.constr_basis]
    simp [weightCoordinates]
  exact LinearMap.congr_fun he h

/-- Polynomial pullback of the full Weyl dot action (also defined for root automorphisms). -/
def dotPolynomialPull (g : (rootSystem H).Aut) :
    MvPolynomial Δ.support K →ₐ[K] MvPolynomial Δ.support K :=
  aeval (fun i => cartanPolynomialGenerator H Δ (g.coweightEquiv (cartanBasis H Δ i)) +
    C (rho H Δ (g.coweightEquiv (cartanBasis H Δ i)) - rho H Δ (cartanBasis H Δ i)))

theorem eval_dotPolynomialPull (g : (rootSystem H).Aut) (μ : H →ₗ[K] K)
    (p : MvPolynomial Δ.support K) :
    aeval (weightCoordinates H Δ μ) (dotPolynomialPull H Δ g p) =
      aeval (weightCoordinates H Δ (dotAction H Δ g μ)) p := by
  have he : (aeval (weightCoordinates H Δ μ)).comp (dotPolynomialPull H Δ g) =
      aeval (weightCoordinates H Δ (dotAction H Δ g μ)) := by
    ext i
    simp only [AlgHom.comp_apply, dotPolynomialPull, aeval_X, map_add,
      eval_cartanPolynomialGenerator, aeval_C, Algebra.algebraMap_self_apply]
    have ht := g.toLinearMap_weightEquiv (μ + rho H Δ) (cartanBasis H Δ i)
    simp only [rootSystem_toLinearMap_apply] at ht
    simp only [weightCoordinates, dotAction, LinearMap.sub_apply, ht, LinearMap.add_apply]
    ring
  exact DFunLike.congr_fun he p

/-- The full Weyl group acting on weights by the genuine dot action. -/
@[instance_reducible] def weylDotMulAction :
    MulAction (rootSystem H).weylGroup (H →ₗ[K] K) where
  smul g μ := dotAction H Δ g μ
  one_smul := dotAction_one H Δ
  mul_smul g h μ := dotAction_mul H Δ g h μ

/-- Equality on all point-invariant polynomials implies equality of Weyl dot orbits. -/
theorem weylDotOrbit_of_invariant_evaluations (μ ν : H →ₗ[K] K)
    (heq : ∀ p : MvPolynomial Δ.support K,
      (∀ (g : (rootSystem H).weylGroup) (η : H →ₗ[K] K),
        aeval (weightCoordinates H Δ (dotAction H Δ g η)) p =
          aeval (weightCoordinates H Δ η) p) →
      aeval (weightCoordinates H Δ μ) p = aeval (weightCoordinates H Δ ν) p) :
    ∃ g : (rootSystem H).weylGroup, dotAction H Δ g ν = μ := by
  let := rootAutomorphism_finite (rootSystem H)
  let := Fintype.ofFinite (rootSystem H).weylGroup
  let := weylDotMulAction H Δ
  exact orbit_eq_of_invariant_polynomials (G := (rootSystem H).weylGroup) (weightCoordinates H Δ)
    (weightCoordinates_injective H Δ) (fun g => dotPolynomialPull H Δ g)
    (fun g η p => eval_dotPolynomialPull H Δ g η p) μ ν heq



/-- Point invariance under the full Weyl group implies membership in the
existing simple-substitution invariant algebra. -/
theorem mem_dotInvariantPolynomials_of_point_invariant
    (p : MvPolynomial Δ.support K)
    (hp : ∀ (g : (rootSystem H).weylGroup) (η : H →ₗ[K] K),
      aeval (weightCoordinates H Δ (dotAction H Δ g η)) p =
        aeval (weightCoordinates H Δ η) p) : p ∈ dotInvariantPolynomials H Δ := by
  intro i
  apply MvPolynomial.funext
  intro x
  let μ : H →ₗ[K] K := (cartanBasis H Δ).constr K x
  have hμ (j : Δ.support) : μ ((generatorBasis H Δ).h' j) = x j := by
    rw [← cartanBasis_apply]
    exact Module.Basis.constr_basis _ _ _ _
  have hx : weightCoordinates H Δ μ = x := by
    funext j
    exact Module.Basis.constr_basis _ _ _ _
  let g : (rootSystem H).weylGroup :=
    ⟨RootPairing.Equiv.reflection (rootSystem H) i, (rootSystem H).reflection_mem_weylGroup i⟩
  have he := hp g μ
  rw [show dotAction H Δ g μ = simpleDotWeight H Δ i μ from
    dotAction_simpleReflection H Δ i μ, hx] at he
  change aeval x _ = aeval x _
  rw [eval_simpleDotSubstitution]
  convert he using 1
  apply congrArg (fun x => aeval x p)
  funext j
  simp only [weightCoordinates, cartanBasis_apply, simpleDotWeight_apply_coroot, hμ]

/-- Conditional converse to Weyl invariance: surjectivity of the actual HC
invariant homomorphism forces equal central characters into one dot orbit. -/
theorem weylDotOrbit_of_centralCharacter_eq
    (hsurj : Function.Surjective (harishChandraInvariantHom H Δ))
    (μ ν : H →ₗ[K] K)
    (heq : centralCharacter H Δ μ = centralCharacter H Δ ν) :
    ∃ g : (rootSystem H).weylGroup, dotAction H Δ g ν = μ := by
  apply weylDotOrbit_of_invariant_evaluations H Δ μ ν
  intro p hp
  obtain ⟨z, hz⟩ := hsurj ⟨p, mem_dotInvariantPolynomials_of_point_invariant H Δ p hp⟩
  have hz' : centralPolynomial H Δ z = p := congrArg Subtype.val hz
  rw [← hz']
  have hc (η : H →ₗ[K] K) : weightCoordinates H Δ η =
      (fun i => η ((generatorBasis H Δ).h' i)) := by
    funext i
    exact congrArg η (cartanBasis_apply H Δ i)
  rw [hc μ, hc ν, eval_centralPolynomial, eval_centralPolynomial]
  exact DFunLike.congr_fun heq z

/-- HC surjectivity makes every central-character fibre finite. -/
theorem centralCharacter_fiber_finite
    (hsurj : Function.Surjective (harishChandraInvariantHom H Δ))
    (ν : H →ₗ[K] K) :
    {μ : H →ₗ[K] K | centralCharacter H Δ μ = centralCharacter H Δ ν}.Finite := by
  apply (weylDotOrbit_finite H Δ ν).subset
  intro μ hμ
  exact weylDotOrbit_of_centralCharacter_eq H Δ hsurj μ ν hμ

end BGG.Center





