import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace BGG.Center
open MvPolynomial
variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ]

/-- The finite collection of exponents of a prescribed total degree. -/
def degreeExponents (d : ℕ) : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_eq (σ := σ) d).toFinset
@[simp] theorem mem_degreeExponents (d : ℕ) (m : σ →₀ ℕ) :
    m ∈ degreeExponents (σ := σ) d ↔ m.degree = d := Set.Finite.mem_toFinset _

/-- The linear form with the supplied coefficients. -/
def coordinateLinearForm (a : σ → K) : MvPolynomial σ K := ∑ i, a i • X i

theorem coordinateLinearForm_pow_expansion (a : σ → K) (d : ℕ) :
    coordinateLinearForm a ^ d = ∑ m ∈ degreeExponents (σ := σ) d,
      ((m.multinomial : K) * m.prod (fun i n => a i ^ n)) • monomial m (1 : K) := by
  classical
  ext m
  simp only [coordinateLinearForm, coeff_linearCombination_X_pow_of_fintype,
    coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', mem_degreeExponents]
  rfl

/-- Applying a linear functional to powers of linear forms is itself a
polynomial in the coefficients of the form. -/
def powerFunctionalPolynomial (f : MvPolynomial σ K →ₗ[K] K) (d : ℕ) : MvPolynomial σ K :=
  ∑ m ∈ degreeExponents (σ := σ) d, monomial m ((m.multinomial : K) * f (monomial m 1))

theorem eval_powerFunctionalPolynomial (f : MvPolynomial σ K →ₗ[K] K) (d : ℕ) (a : σ → K) :
    eval a (powerFunctionalPolynomial f d) = f (coordinateLinearForm a ^ d) := by
  rw [coordinateLinearForm_pow_expansion]
  simp only [powerFunctionalPolynomial, map_sum, map_smul, eval_monomial, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro m hm
  ring

theorem coeff_powerFunctionalPolynomial (f : MvPolynomial σ K →ₗ[K] K) (d : ℕ)
    (m : σ →₀ ℕ) (hm : m.degree = d) :
    (powerFunctionalPolynomial f d).coeff m = (m.multinomial : K) * f (monomial m 1) := by
  classical
  simp only [powerFunctionalPolynomial, coeff_sum, coeff_monomial]
  simp [hm]

/-- The nonnegative integer grid suffices to test annihilation of an entire
homogeneous component. -/
theorem functional_zero_on_homogeneous_of_nat_powers
    (f : MvPolynomial σ K →ₗ[K] K) (d : ℕ)
    (hf : ∀ a : σ → ℕ, f (coordinateLinearForm (fun i => (a i : K)) ^ d) = 0)
    {p : MvPolynomial σ K} (hp : p.IsHomogeneous d) : f p = 0 := by
  classical
  have hq : powerFunctionalPolynomial f d = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → K))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro a ha
    choose n hn using (fun i => ha i (Set.mem_univ i))
    rw [map_zero, eval_powerFunctionalPolynomial]
    convert hf n using 1
    congr 2
    exact congrArg coordinateLinearForm (funext (fun i => (hn i).symm))
  have hmono (m : σ →₀ ℕ) (hm : m.degree = d) : f (monomial m 1) = 0 := by
    have he := congrArg (fun q : MvPolynomial σ K => q.coeff m) hq
    rw [coeff_powerFunctionalPolynomial f d m hm] at he
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at he
    apply (mul_eq_zero.mp he).resolve_left
    exact_mod_cast (Nat.ne_of_gt (Nat.multinomial_pos m.support m))
  rw [p.as_sum]
  simp only [map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hd : m.degree = d := by simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hp (mem_support_iff.mp hm)
  rw [show monomial m (p.coeff m) = p.coeff m • monomial m (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, hmono m hd, smul_zero]

/-- Nonnegative integer linear forms already have powers spanning each
homogeneous component. -/
theorem homogeneous_mem_span_nat_powers (d : ℕ) {p : MvPolynomial σ K}
    (hp : p.IsHomogeneous d) :
    p ∈ Submodule.span K (Set.range fun a : σ → ℕ =>
      coordinateLinearForm (fun i => (a i : K)) ^ d) := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ p).mp
  intro f hf
  apply functional_zero_on_homogeneous_of_nat_powers f d ?_ hp
  intro a
  exact (Submodule.mem_dualAnnihilator f).mp hf _ (Submodule.subset_span (Set.mem_range_self a))




/-- The precise homogeneous spanning equality on the nonnegative integer grid. -/
theorem span_nat_powers_eq_homogeneous (d : ℕ) :
    Submodule.span K (Set.range fun a : σ → ℕ =>
      coordinateLinearForm (fun i => (a i : K)) ^ d) = homogeneousSubmodule σ K d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro p ⟨a,rfl⟩
    have hh : (coordinateLinearForm (fun i => (a i : K))).IsHomogeneous 1 := by
      apply (homogeneousSubmodule σ K 1).sum_mem
      intro i hi
      exact (homogeneousSubmodule σ K 1).smul_mem _ (isHomogeneous_X K i)
    change ((coordinateLinearForm (fun i => (a i : K))) ^ d).IsHomogeneous d
    simpa only [one_mul] using hh.pow d
  · intro p hp
    exact homogeneous_mem_span_nat_powers d hp

section Average
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module K V]

/-- Reynolds averaging for a finite linear group action. -/
def finiteGroupAverage (ρ : G →* Module.End K V) : V →ₗ[K] V :=
  (Fintype.card G : K)⁻¹ • ∑ g : G, ρ g

theorem finiteGroupAverage_fixed (ρ : G →* Module.End K V) (v : V)
    (hv : ∀ g, ρ g v = v) : finiteGroupAverage ρ v = v := by
  have hn : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [finiteGroupAverage, LinearMap.smul_apply, LinearMap.sum_apply, hv,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem finiteGroupAverage_invariant (ρ : G →* Module.End K V) (v : V) (h : G) :
    ρ h (finiteGroupAverage ρ v) = finiteGroupAverage ρ v := by
  simp only [finiteGroupAverage, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  have he (g : G) : ρ h (ρ g v) = ρ (h*g) v := by rw [map_mul]; rfl
  simp only [he]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => rfl)

/-- Averaging any spanning family spans every fixed vector in its original span. -/
theorem invariant_mem_span_averages (ρ : G →* Module.End K V) (s : Set V) {v : V}
    (hv : v ∈ Submodule.span K s) (hfix : ∀ g, ρ g v = v) :
    v ∈ Submodule.span K (finiteGroupAverage ρ '' s) := by
  rw [← Submodule.map_span]
  exact ⟨v, hv, finiteGroupAverage_fixed ρ v hfix⟩
end Average

/-- Finite-group averages of nonnegative integral linear-form powers span
all homogeneous invariants. -/
theorem invariant_homogeneous_mem_span_average_nat_powers
    {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Module.End K (MvPolynomial σ K)) (d : ℕ)
    {p : MvPolynomial σ K} (hp : p.IsHomogeneous d) (hfix : ∀ g, ρ g p = p) :
    p ∈ Submodule.span K (Set.range fun a : σ → ℕ =>
      finiteGroupAverage ρ (coordinateLinearForm (fun i => (a i : K)) ^ d)) := by
  have h := invariant_mem_span_averages ρ _ (homogeneous_mem_span_nat_powers d hp) hfix
  simpa only [← Set.range_comp, Function.comp_def] using h

end BGG.Center

