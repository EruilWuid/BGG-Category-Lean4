import BGG.Verma.RootWallDensity
import BGG.Center.RootWallFactors
import Mathlib.Algebra.Polynomial.Roots

/-! Polynomial density on integral root walls even after imposing a negative half-space. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical

/-- Eventual vanishing on an integral affine half-line implies vanishing at its initial point. -/
theorem polynomial_zero_of_integer_halfline {K σ : Type*} [Field K] [CharZero K]
    (p : MvPolynomial σ K) (x d : σ → K) (bound : ℕ)
    (hp : ∀ m : ℕ, bound ≤ m → MvPolynomial.aeval (fun i => x i - (m : K) * d i) p = 0) :
    MvPolynomial.aeval x p = 0 := by
  let q : Polynomial K := MvPolynomial.aeval
    (fun i => Polynomial.C (x i) - Polynomial.X * Polynomial.C (d i)) p
  have he (t : K) : q.eval t = MvPolynomial.aeval (fun i => x i - t * d i) p := by
    change ((Polynomial.aeval t).comp (MvPolynomial.aeval _)) p = _
    congr 1
    ext i
    simp
    ring
  have hq : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hi : Function.Injective (fun m : ℕ => ((m + bound : ℕ) : K)) := by
      intro a b hab
      exact Nat.add_right_cancel (Nat.cast_injective hab)
    apply (Set.infinite_range_of_injective hi).mono
    rintro t ⟨m,rfl⟩
    change q.eval _ = 0
    rw [he]
    exact hp (m + bound) (by omega)
  have hz := he 0
  simpa only [hq, Polynomial.eval_zero, Polynomial.coeff_zero, zero_mul, sub_zero] using hz.symm

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- An integral direction parallel to one root wall and positive on another suffices for half-space density. -/
theorem polynomial_zero_on_root_wall_halfspace_of_direction
    (p : MvPolynomial Δ.support K) (γ α : H.root) (r : ℤ) (N : ℕ)
    (δ : H →ₗ[K] K) (hδ : Center.IntegralWeight H Δ δ)
    (hγ : δ ((rootSystem H).coroot γ) = 0)
    (d : ℕ) (hd : 0 < d) (hα : δ ((rootSystem H).coroot α) = (d : K))
    (hp : ∀ lam : H →ₗ[K] K, Center.IntegralWeight H Δ lam →
      (lam + Center.rho H Δ) ((rootSystem H).coroot γ) = (r : K) →
      (∃ q : ℕ, N ≤ q ∧ (lam + Center.rho H Δ) ((rootSystem H).coroot α) = -(q : K)) →
      MvPolynomial.aeval (Center.weightCoordinates H Δ lam) p = 0)
    (lam : H →ₗ[K] K)
    (hlam : (lam + Center.rho H Δ) ((rootSystem H).coroot γ) = (r : K)) :
    MvPolynomial.aeval (Center.weightCoordinates H Δ lam) p = 0 := by
  apply polynomial_zero_on_root_wall H Δ p γ r _ lam hlam
  intro μ hμ hw
  have hρ : Center.IntegralWeight H Δ (Center.rho H Δ) := by
    intro i
    exact ⟨1, by simp only [Center.rho_coroot, Int.cast_one]⟩
  obtain ⟨zμ,hzμ⟩ := integralWeight_coroot H Δ μ hμ α
  obtain ⟨zρ,hzρ⟩ := integralWeight_coroot H Δ (Center.rho H Δ) hρ α
  let z := zμ + zρ
  have hz : (μ + Center.rho H Δ) ((rootSystem H).coroot α) = (z : K) := by
    simp only [LinearMap.add_apply, hzμ, hzρ, z, Int.cast_add]
  apply polynomial_zero_of_integer_halfline p (Center.weightCoordinates H Δ μ)
    (Center.weightCoordinates H Δ δ) (z.natAbs + N + 1)
  intro m hm
  have hi : Center.IntegralWeight H Δ (μ - (m : K) • δ) := by
    intro i
    obtain ⟨a,ha⟩ := hμ i
    obtain ⟨b,hb⟩ := hδ i
    refine ⟨a - (m : ℤ) * b, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ha, hb,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  have hwall : (μ - (m : K) • δ + Center.rho H Δ) ((rootSystem H).coroot γ) = (r : K) := by
    simpa only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hγ, mul_zero, sub_zero] using hw
  have hmn : (N : ℤ) ≤ (m : ℤ) * (d : ℤ) - z := by
    have hp : m ≤ m * d := Nat.le_mul_of_pos_right m hd
    have hp' : (m : ℤ) ≤ (m : ℤ) * (d : ℤ) := by exact_mod_cast hp
    have hzle : z ≤ (z.natAbs : ℤ) := Int.le_natAbs
    omega
  let q := ((m : ℤ) * (d : ℤ) - z).toNat
  have hq : (q : ℤ) = (m : ℤ) * (d : ℤ) - z := Int.toNat_of_nonneg (by omega)
  have hqN : N ≤ q := by omega
  have hvalue : (μ - (m : K) • δ + Center.rho H Δ) ((rootSystem H).coroot α) = -(q : K) := by
    have hqK := congrArg (fun a : ℤ => (a : K)) hq
    push_cast at hqK
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hα]
    simp only [LinearMap.add_apply] at hz
    linear_combination hz + hqK
  have he := hp (μ - (m : K) • δ) hi hwall ⟨q,hqN,hvalue⟩
  exact he

/-- Two distinct positive coroots admit an integral wall-parallel direction with positive value on the second. -/
theorem exists_integral_wall_direction (γ α : H.root) (hγ : Δ.IsPos γ) (hα : Δ.IsPos α)
    (hne : γ ≠ α) :
    ∃ δ : H →ₗ[K] K, Center.IntegralWeight H Δ δ ∧ δ ((rootSystem H).coroot γ) = 0 ∧
      ∃ d : ℕ, 0 < d ∧ δ ((rootSystem H).coroot α) = (d : K) := by
  let b := Center.cartanBasis H Δ
  have hint (i : Δ.support) : Center.IntegralWeight H Δ (b.coord i) := by
    intro j
    refine ⟨if i = j then 1 else 0, ?_⟩
    rw [← Center.cartanBasis_apply H Δ j]
    change (b.repr (b j)) i = ((if i = j then 1 else 0 : ℤ) : K)
    rw [Basis.repr_self]
    simp only [Finsupp.single_apply]
    split_ifs <;> simp_all
  have hli : LinearIndependent K ![(rootSystem H).coroot γ, (rootSystem H).coroot α] := by
    by_contra hdep
    rcases RootPairing.IsReduced.eq_or_eq_neg (P:=(rootSystem H).flip) γ α hdep with he | he
    · exact hne ((rootSystem H).coroot.injective he)
    · have hi := (rootSystem H).coroot_eq_neg_iff.mp he
      have hr : (rootSystem H).root γ = -(rootSystem H).root α := by
        rw [hi, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
      exact Center.positive_root_ne_neg H Δ hγ hα hr
  obtain ⟨j,hj⟩ : ∃ j, b.coord j ((rootSystem H).coroot γ) ≠ 0 := by
    by_contra! hz
    apply (rootSystem H).flip.ne_zero γ
    apply b.repr.injective
    ext i
    simpa only [RootPairing.flip_root, map_zero, Finsupp.zero_apply, Basis.coord_apply] using hz i
  obtain ⟨i,hi⟩ : ∃ i, b.coord j ((rootSystem H).coroot γ) * b.coord i ((rootSystem H).coroot α) -
      b.coord i ((rootSystem H).coroot γ) * b.coord j ((rootSystem H).coroot α) ≠ 0 := by
    by_contra! hz
    have he : (-b.coord j ((rootSystem H).coroot α)) • (rootSystem H).coroot γ +
        b.coord j ((rootSystem H).coroot γ) • (rootSystem H).coroot α = 0 := by
      apply b.repr.injective
      ext i
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        map_zero, Finsupp.zero_apply]
      change -b.coord j ((rootSystem H).coroot α) * b.coord i ((rootSystem H).coroot γ) +
        b.coord j ((rootSystem H).coroot γ) * b.coord i ((rootSystem H).coroot α) = 0
      linear_combination hz i
    exact hj ((LinearIndependent.pair_iff.mp hli) _ _ he).2
  obtain ⟨a,ha⟩ := integralWeight_coroot H Δ (b.coord j) (hint j) γ
  obtain ⟨c,hc⟩ := integralWeight_coroot H Δ (b.coord i) (hint i) γ
  let δ : H →ₗ[K] K := (a : K) • b.coord i - (c : K) • b.coord j
  have hδ : Center.IntegralWeight H Δ δ := by
    intro k
    obtain ⟨s,hs⟩ := hint i k
    obtain ⟨t,ht⟩ := hint j k
    refine ⟨a*s-c*t, ?_⟩
    simp only [δ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hs, ht,
      Int.cast_sub, Int.cast_mul]
  have hδγ : δ ((rootSystem H).coroot γ) = 0 := by
    simp only [δ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ha, hc]
    ring
  have hδα : δ ((rootSystem H).coroot α) ≠ 0 := by
    simpa only [δ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ← ha, ← hc] using hi
  obtain ⟨z,hz⟩ := integralWeight_coroot H Δ δ hδ α
  have hz0 : z ≠ 0 := by intro he; exact hδα (by simpa only [he,Int.cast_zero] using hz)
  rcases lt_or_gt_of_ne hz0 with hn | hp
  · have hδneg : Center.IntegralWeight H Δ (-δ) := by
      intro k
      obtain ⟨s,hs⟩ := hδ k
      exact ⟨-s, by simp only [LinearMap.neg_apply,hs,Int.cast_neg]⟩
    have hnat : (((-z).toNat : ℕ) : K) = (-z : K) := by
      have he := congrArg (fun a : ℤ => (a : K)) (Int.toNat_of_nonneg (neg_nonneg.mpr hn.le))
      simpa only [Int.cast_natCast, Int.cast_neg] using he
    exact ⟨-δ,hδneg,by simpa only [LinearMap.neg_apply,hδγ,neg_zero],(-z).toNat,
      by omega,by simpa only [LinearMap.neg_apply,hz,hnat]⟩
  · have hnat : ((z.toNat : ℕ) : K) = (z : K) := by
      exact_mod_cast (Int.toNat_of_nonneg hp.le)
    exact ⟨δ,hδ,hδγ,z.toNat,by omega,by simpa only [hnat] using hz⟩

/-- Integral points remain polynomially dense on a positive-root wall after any fixed negative cutoff in another positive-root direction. -/
theorem polynomial_zero_on_root_wall_halfspace
    (p : MvPolynomial Δ.support K) (γ α : H.root) (hγ : Δ.IsPos γ) (hα : Δ.IsPos α)
    (hne : γ ≠ α) (r : ℤ) (N : ℕ)
    (hp : ∀ lam : H →ₗ[K] K, Center.IntegralWeight H Δ lam →
      (lam + Center.rho H Δ) ((rootSystem H).coroot γ) = (r : K) →
      (∃ q : ℕ, N ≤ q ∧ (lam + Center.rho H Δ) ((rootSystem H).coroot α) = -(q : K)) →
      MvPolynomial.aeval (Center.weightCoordinates H Δ lam) p = 0)
    (lam : H →ₗ[K] K)
    (hlam : (lam + Center.rho H Δ) ((rootSystem H).coroot γ) = (r : K)) :
    MvPolynomial.aeval (Center.weightCoordinates H Δ lam) p = 0 := by
  obtain ⟨δ,hδ,hδγ,d,hd,hδα⟩ := exists_integral_wall_direction H Δ γ α hγ hα hne
  exact polynomial_zero_on_root_wall_halfspace_of_direction H Δ p γ α r N δ hδ hδγ d hd hδα hp lam hlam

end BGG.Verma
