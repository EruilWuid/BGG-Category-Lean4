import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! A differential criterion for injectivity of restriction to the Cartan variables. -/
noncomputable section
namespace BGG.Center
open MvPolynomial Finsupp
variable {R σ : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- Total degree in the variables transverse to the Cartan. -/
def transverseDegree (d : σ →₀ ℕ) : ℕ := d.sum (fun _ n => n)

@[simp] theorem transverseDegree_add (d e : σ →₀ ℕ) :
    transverseDegree (d+e) = transverseDegree d + transverseDegree e := by
  simp [transverseDegree, Finsupp.sum_add_index']

@[simp] theorem transverseDegree_single (i : σ) (n : ℕ) :
    transverseDegree (Finsupp.single i n) = n := by
  simp [transverseDegree]

/-- Vanishing to order n in the transverse variables, with arbitrary coefficient ring. -/
def VanishesToOrder (n : ℕ) (p : MvPolynomial σ R) : Prop :=
  ∀ d, transverseDegree d < n → p.coeff d = 0

/-- A triangular system of first-order equations has no nonzero solution with zero
constant term. The error operators preserve the transverse order filtration. -/
theorem eq_zero_of_triangular_differential
    (c : σ → R) (hc : ∀ i, c i ≠ 0)
    (T : σ → MvPolynomial σ R → MvPolynomial σ R)
    (hT : ∀ i n p, VanishesToOrder n p → VanishesToOrder n (T i p))
    (p : MvPolynomial σ R) (hp : p.coeff 0 = 0)
    (hD : ∀ i, C (c i) * pderiv i p + T i p = 0) : p = 0 := by
  classical
  have hcoeff : ∀ n d, transverseDegree d = n → p.coeff d = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro d hd
      by_cases hdz : d = 0
      · simpa [hdz] using hp
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra h
        apply hdz
        ext i
        simpa using not_exists.mp h i
      have hle : Finsupp.single i 1 ≤ d := by
        intro j
        by_cases hj : j = i
        · subst j; simpa using Nat.one_le_iff_ne_zero.mpr hi
        · simp [Finsupp.single_eq_of_ne hj]
      let e := d - Finsupp.single i 1
      have he : e + Finsupp.single i 1 = d := tsub_add_cancel_of_le hle
      have hed : transverseDegree e + 1 = n := by
        rw [← hd, ← he, transverseDegree_add, transverseDegree_single]
      have hporder : VanishesToOrder n p := fun a ha => ih _ ha a rfl
      have hTe : (T i p).coeff e = 0 := hT i n p hporder e (by omega)
      have h := congrArg (fun q : MvPolynomial σ R => q.coeff e) (hD i)
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul,
        coeff_pderiv, hTe, add_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, he] at h
      have hn : ((e i : ℕ) : R) + 1 ≠ 0 := by
        exact_mod_cast (Nat.succ_ne_zero (e i))
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hc i))).resolve_right hn
  ext d
  exact hcoeff _ d rfl

section Derivations
variable {A : Type*} [CommRing A]

/-- A derivation preserving an ideal preserves every power of that ideal. -/
theorem derivation_preserves_ideal_powers (D : Derivation ℤ A A) (I : Ideal A)
    (hI : ∀ x ∈ I, D x ∈ I) (n : ℕ) : ∀ x ∈ I^n, D x ∈ I^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [D.leibniz]
      change a * D b + b * D a ∈ I^n*I
      apply Ideal.add_mem
      · exact Ideal.mul_mem_mul ha (hI b hb)
      · simpa only [mul_comm (D a) b] using Ideal.mul_mem_mul (ih a ha) hb
    · intro a b ha hb
      simpa only [map_add] using Ideal.add_mem _ ha hb
end Derivations

/-- The transverse ideal is precisely the kernel of restriction to zero variables. -/
theorem mem_transverseIdeal_iff (p : MvPolynomial σ R) :
    p ∈ idealOfVars σ R ↔ p.coeff 0 = 0 := by
  rw [← pow_one (idealOfVars σ R), mem_pow_idealOfVars_iff']
  simp only [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff]
  simp

/-- Checking the variables suffices for a derivation to preserve the transverse ideal. -/
theorem derivation_preserves_transverseIdeal (D : Derivation ℤ (MvPolynomial σ R) (MvPolynomial σ R))
    (hX : ∀ i, (D (X i)).coeff 0 = 0) :
    ∀ p ∈ idealOfVars σ R, D p ∈ idealOfVars σ R := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i, rfl⟩ := hq
    exact (mem_transverseIdeal_iff _).mpr (hX i)
  | zero => simpa only [map_zero] using (idealOfVars σ R).zero_mem
  | add a b ha hb iha ihb => simpa only [map_add] using (idealOfVars σ R).add_mem iha ihb
  | smul a b hb ih =>
    change D (a*b) ∈ idealOfVars σ R
    rw [D.leibniz]
    change a*D b + b*D a ∈ idealOfVars σ R
    exact (idealOfVars σ R).add_mem
      ((idealOfVars σ R).mul_mem_left a ih) ((idealOfVars σ R).mul_mem_right _ hb)

/-- Restriction to the transverse origin is injective on joint constants of derivations
whose transverse linear part is diagonal and nonzero. No invariant-theory assumption
or restriction theorem is used. -/
theorem eq_zero_of_derivations_of_restriction_zero [DecidableEq σ]
    (D : σ → Derivation ℤ (MvPolynomial σ R) (MvPolynomial σ R))
    (c : σ → R) (hc : ∀ i, c i ≠ 0)
    (hX : ∀ i j, (D i (X j)).coeff 0 = if i=j then c i else 0)
    (p : MvPolynomial σ R) (hp : p.coeff 0 = 0) (hD : ∀ i, D i p = 0) : p = 0 := by
  classical
  let T (i : σ) : Derivation ℤ (MvPolynomial σ R) (MvPolynomial σ R) :=
    D i - (C (c i) : MvPolynomial σ R) • (pderiv i : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)).restrictScalars ℤ
  have hTX (i j : σ) : (T i (X j)).coeff 0 = 0 := by
    by_cases h : i=j
    · subst j
      simp [T, hX, smul_eq_mul]
    · simp [T, hX, h, Ne.symm h, pderiv_X, smul_eq_mul]
  have hTpres : ∀ i n q, VanishesToOrder n q → VanishesToOrder n (T i q) := by
    intro i n q hq
    exact (mem_pow_idealOfVars_iff' n (T i q)).mp
      (derivation_preserves_ideal_powers (T i) (idealOfVars σ R)
        (derivation_preserves_transverseIdeal (T i) (hTX i)) n q
        ((mem_pow_idealOfVars_iff' n q).mpr hq))
  apply eq_zero_of_triangular_differential c hc (fun i => T i) hTpres p hp
  intro i
  change C (c i) * pderiv i p + (D i p - C (c i) * pderiv i p) = 0
  rw [hD i]
  ring

end BGG.Center






