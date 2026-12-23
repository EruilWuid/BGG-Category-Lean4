import BGG.Center.AffineTop
import BGG.Center.WeylPolynomialAction
import BGG.Center.TopImage

/-! Highest components of dot invariants are ordinary Weyl invariant. -/
noncomputable section
namespace BGG.Center
open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The linear part of the simple dot substitution. -/
def simpleOrdinarySubstitution (i : Δ.support) :
    MvPolynomial Δ.support K →ₐ[K] MvPolynomial Δ.support K :=
  aeval (fun j => X j - X i * C ((generatorBasis H Δ).A i j : K))

theorem ordinaryPolynomialAction_simpleReflection (i : Δ.support) (p : MvPolynomial Δ.support K) :
    ordinaryPolynomialAction H Δ
      ⟨RootPairing.Equiv.reflection (rootSystem H) i,
        Subgroup.subset_closure (Set.mem_range_self i)⟩ p = simpleOrdinarySubstitution H Δ i p := by
  have he : linearPolynomialMap (cartanBasis H Δ)
      (ordinaryCartanAction H Δ ⟨RootPairing.Equiv.reflection (rootSystem H) i,
        Subgroup.subset_closure (Set.mem_range_self i)⟩) = simpleOrdinarySubstitution H Δ i := by
    ext j : 1
    simp only [linearPolynomialMap, simpleOrdinarySubstitution, aeval_X]
    rw [ordinaryCartanAction_simpleReflection, map_sub, map_smul, Basis.constr_basis]
    have hc : (rootSystem H).coroot i = cartanBasis H Δ i := by
      rw [cartanBasis_apply]
      exact (Subtype.ext (generatorBasis_h H Δ i)).symm
    rw [hc, Basis.constr_basis, ← generatorBasis_baseSupp, cartanBasis_apply,
      LieAlgebra.Basis.baseSupp_apply_h', smul_eq_C_mul, mul_comm]
  exact DFunLike.congr_fun he p

/-- The highest component of a polynomial fixed by a simple dot reflection is
fixed by the corresponding ordinary reflection. -/
theorem simpleDotInvariant_homogeneousComponent (i : Δ.support)
    (p : MvPolynomial Δ.support K) (d : ℕ) (hd : p.totalDegree ≤ d)
    (hp : simpleDotSubstitution H Δ i p = p) :
    simpleOrdinarySubstitution H Δ i (homogeneousComponent d p) = homogeneousComponent d p := by
  have hF (j : Δ.support) : simpleDotSubstitution H Δ i (X j) =
      simpleOrdinarySubstitution H Δ i (X j) + C (-((generatorBasis H Δ).A i j : K)) := by
    simp only [simpleDotSubstitution, simpleOrdinarySubstitution, aeval_X, map_neg]
    ring
  have hG (j : Δ.support) : (simpleOrdinarySubstitution H Δ i (X j)).IsHomogeneous 1 := by
    rw [simpleOrdinarySubstitution, aeval_X]
    apply (isHomogeneous_X K j).sub
    simpa only [add_zero] using (isHomogeneous_X K i).mul
      (isHomogeneous_C Δ.support ((generatorBasis H Δ).A i j : K))
  have he := affine_homogeneousComponent (simpleDotSubstitution H Δ i)
    (simpleOrdinarySubstitution H Δ i) (fun j => -((generatorBasis H Δ).A i j : K)) hF hG p d hd
  rw [hp] at he
  exact he.symm

/-- Simple reflection invariance implies invariance under the full Weyl group. -/
theorem ordinaryPolynomialAction_fixed_of_simple (p : MvPolynomial Δ.support K)
    (hp : ∀ i, simpleOrdinarySubstitution H Δ i p = p)
    (g : simpleReflectionGroup H Δ) : ordinaryPolynomialAction H Δ g p = p := by
  rcases g with ⟨g,hg⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [ordinaryPolynomialAction_simpleReflection, hp]
  | one =>
    change ordinaryPolynomialAction H Δ 1 p = p
    rw [map_one, Module.End.one_apply]
  | mul x y hx hy ihx ihy =>
    change ordinaryPolynomialAction H Δ (⟨x,hx⟩ * ⟨y,hy⟩) p = p
    rw [map_mul, Module.End.mul_apply, ihy, ihx]
  | inv x hx ih =>
    have he := congrArg (ordinaryPolynomialAction H Δ (⟨x,hx⟩ : simpleReflectionGroup H Δ)⁻¹) ih
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at he
    exact he.symm

/-- Every highest homogeneous component of a dot-invariant polynomial is an
ordinary Weyl invariant. The degree bound allows zero components above the degree. -/
theorem dotInvariant_homogeneousComponent (p : dotInvariantPolynomials H Δ)
    (d : ℕ) (hd : (p : MvPolynomial Δ.support K).totalDegree ≤ d)
    (g : simpleReflectionGroup H Δ) :
    ordinaryPolynomialAction H Δ g (homogeneousComponent d (p : MvPolynomial Δ.support K)) =
      homogeneousComponent d (p : MvPolynomial Δ.support K) := by
  apply ordinaryPolynomialAction_fixed_of_simple
  intro i
  exact simpleDotInvariant_homogeneousComponent H Δ i p d hd (p.property i)

/-- The actual HC top image consists of ordinary Weyl invariants. -/
theorem harishChandraTopImage_invariant (d : ℕ) {p : MvPolynomial Δ.support K}
    (hp : p ∈ harishChandraTopImage H Δ d) (g : simpleReflectionGroup H Δ) :
    ordinaryPolynomialAction H Δ g p = p := by
  obtain ⟨z,hz,rfl⟩ := (mem_harishChandraTopImage H Δ d p).mp hp
  exact dotInvariant_homogeneousComponent H Δ (harishChandraInvariantHom H Δ z) d hz g

end BGG.Center


