import BGG.Center.ShapovalovDeterminantFormula

/-! The positive-root simplicity criterion for actual Verma modules, with arbitrary highest weight. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Outside all positive integral root walls, every actual weight determinant is nonzero. -/
theorem shapovalovDeterminant_ne_zero_of_no_positive_wall (lam : H →ₗ[K] K)
    (h : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n →
      (lam + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (n : K))
    (ν : H →ₗ[K] K) :
    Center.cartanEvaluation H Δ lam (shapovalovDeterminant H Δ ν) ≠ 0 := by
  obtain ⟨c,hc,he⟩ := Center.shapovalovDeterminant_formula_map H Δ ν
    (MvPolynomial.aeval (Center.weightCoordinates H Δ lam))
  have heval := Center.eval_cartanPolynomial H Δ lam (shapovalovDeterminant H Δ ν)
  have hcoord : Center.weightCoordinates H Δ lam =
      (fun i => lam ((generatorBasis H Δ).h' i)) := by
    funext i
    exact congrArg lam (Center.cartanBasis_apply H Δ i)
  rw [← hcoord] at heval
  rw [heval] at he
  rw [he]
  apply mul_ne_zero (by simpa using hc)
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply pow_ne_zero
  rw [Center.eval_rootWallPolynomial]
  exact sub_ne_zero.mpr (h i.1.val i.1.property (i.2.val+1) (Nat.zero_lt_succ _))

/-- A positive integral root wall gives a proper nonzero Verma submodule. -/
theorem not_simple_of_positive_wall (lam : H →ₗ[K] K) (a : H.root) (ha : Δ.IsPos a)
    (n : ℕ) (hn : 0 < n)
    (hw : (lam + Center.rho H Δ) ((rootSystem H).coroot a) = (n : K)) :
    ¬ IsSimpleModule (UniversalEnvelopingAlgebra K L) (Space H Δ lam) := by
  intro hs
  letI := hs
  obtain ⟨f,hf⟩ := embeds_positive_root H Δ lam a ha n hw
  have hf0 : f ≠ 0 := by
    intro hz
    apply generator_ne_zero H Δ (lam - (n : K) • (rootSystem H).root a)
    apply hf
    simp only [hz,LinearMap.zero_apply]
  have he := highestWeight_eq_of_equiv H Δ
    (LinearEquiv.ofBijective f ⟨hf,LinearMap.surjective_of_ne_zero hf0⟩)
  have hz := sub_eq_self.mp he
  exact (smul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
    ((rootSystem H).ne_zero a)) hz

/-- Humphreys 4.8: no positive integral shifted coroot value is equivalent to actual Verma simplicity. -/
theorem simple_iff_no_positive_wall (lam : H →ₗ[K] K) :
    IsSimpleModule (UniversalEnvelopingAlgebra K L) (Space H Δ lam) ↔
      ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n →
        (lam + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (n : K) := by
  constructor
  · intro hs a ha n hn hw
    exact not_simple_of_positive_wall H Δ lam a ha n hn hw hs
  · intro h
    exact (simple_iff_shapovalovDeterminants H Δ lam).mpr
      (shapovalovDeterminant_ne_zero_of_no_positive_wall H Δ lam h)

end BGG.Verma
