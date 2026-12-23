import BGG.Center.RootWallPolynomial
import BGG.Verma.IntegralRootEmbedding
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Distinct positive-root walls give nonassociated irreducible polynomial factors. -/
noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular MvPolynomial
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The affine Cartan polynomial remembers both its Cartan vector and its constant. -/
theorem affineCartanPolynomial_eq_iff (h h' : H) (c c' : K) :
    affineCartanPolynomial H Δ h c = affineCartanPolynomial H Δ h' c' ↔
      h = h' ∧ c = c' := by
  constructor
  · intro he
    have hc : c = c' := by
      have h0 := congrArg (aeval (weightCoordinates H Δ (0 : H →ₗ[K] K))) he
      simpa only [eval_affineCartanPolynomial, LinearMap.zero_apply, zero_add] using h0
    refine ⟨?_, hc⟩
    apply (cartanBasis H Δ).repr.injective
    ext i
    have hi := congrArg (aeval (weightCoordinates H Δ ((cartanBasis H Δ).coord i))) he
    rw [eval_affineCartanPolynomial, eval_affineCartanPolynomial, hc] at hi
    exact add_right_cancel hi
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Multiplication by a scalar scales the actual linear part and constant together. -/
theorem affineCartanPolynomial_smul (u : K) (h : H) (c : K) :
    affineCartanPolynomial H Δ (u • h) (u * c) = C u * affineCartanPolynomial H Δ h c := by
  simp only [affineCartanPolynomial, map_smul, C_mul, mul_add]
  rw [MvPolynomial.smul_eq_C_mul]

/-- Associated affine factors differ by a nonzero scalar on both pieces. -/
theorem affineCartanPolynomial_associated {h h' : H} {c c' : K}
    (he : Associated (affineCartanPolynomial H Δ h c) (affineCartanPolynomial H Δ h' c')) :
    ∃ u : K, IsUnit u ∧ h' = u • h ∧ c' = u * c := by
  obtain ⟨v,hv⟩ := he
  obtain ⟨u,hu,hvu⟩ := isUnit_iff_eq_C_of_isReduced.mp v.isUnit
  rw [hvu, mul_comm, ← affineCartanPolynomial_smul] at hv
  have hp := (affineCartanPolynomial_eq_iff H Δ _ _ _ _).mp hv
  exact ⟨u,hu,hp.1.symm,hp.2.symm⟩

/-- Positive roots cannot be negatives of one another. -/
theorem positive_root_ne_neg {a b : H.root} (ha : Δ.IsPos a) (hb : Δ.IsPos b) :
    (rootSystem H).root a ≠ -(rootSystem H).root b := by
  intro he
  have h₁ := Verma.weightLE_of_sub_eq_nat_root H Δ a ha 1
    (μ:=0) (lam:=(rootSystem H).root a) (by simp)
  have h₂ := Verma.weightLE_of_sub_eq_nat_root H Δ b hb 1
    (μ:=(rootSystem H).root a) (lam:=0) (by simp [he])
  exact (rootSystem H).ne_zero a (weightLE_antisymm Δ.linearIndepOn_root h₁ h₂).symm

/-- Association of positive-root wall factors forces equality of root and integer labels. -/
theorem rootWallPolynomial_associated_iff (a b : H.root) (ha : Δ.IsPos a) (hb : Δ.IsPos b)
    (r s : ℕ) : Associated (rootWallPolynomial H Δ a r) (rootWallPolynomial H Δ b s) ↔
      a = b ∧ r = s := by
  constructor
  · intro he
    obtain ⟨u,hu,hh,hc⟩ := affineCartanPolynomial_associated H Δ he
    have hdep : ¬ LinearIndependent K ![(rootSystem H).coroot a, (rootSystem H).coroot b] := by
      intro hli
      have hzero : u • (rootSystem H).coroot a + (-1 : K) • (rootSystem H).coroot b = 0 := by
        rw [← hh]
        simp
      have hz := (LinearIndependent.pair_iff.mp hli) u (-1) hzero
      exact (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) hz.2
    have hab : a = b := by
      rcases RootPairing.IsReduced.eq_or_eq_neg (P:=(rootSystem H).flip) a b hdep with h | h
      · exact (rootSystem H).coroot.injective h
      · have hi := (rootSystem H).coroot_eq_neg_iff.mp h
        have hr : (rootSystem H).root a = -(rootSystem H).root b := by
          rw [hi, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
        exact (positive_root_ne_neg H Δ ha hb hr).elim
    subst b
    have hu1 : u = 1 := (smul_left_injective K ((rootSystem H).flip.ne_zero a)) (by
      change u • (rootSystem H).coroot a = (1 : K) • (rootSystem H).coroot a
      rw [one_smul]
      exact hh.symm)
    have hrs : r = s := by
      have heq : (s : K) = (r : K) := by
        simpa only [hu1, one_mul, sub_right_inj] using hc
      exact (Nat.cast_injective heq).symm
    exact ⟨rfl,hrs⟩
  · rintro ⟨rfl,rfl⟩
    exact Associated.refl _

/-- Actual root-wall factors are prime in the Cartan polynomial ring. -/
theorem rootWallPolynomial_prime (a : H.root) (r : ℕ) :
    Prime (rootWallPolynomial H Δ a r) :=
  (rootWallPolynomial_irreducible H Δ a r).prime

end BGG.Center
