import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Degree induction for lifting polynomial invariants from their highest homogeneous parts. -/
noncomputable section
namespace BGG.Center
open MvPolynomial
variable {K σ A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Removing a vanishing highest homogeneous component strictly lowers the degree,
unless the polynomial is already zero. -/
theorem eq_zero_or_totalDegree_lt_of_top_zero (p : MvPolynomial σ K) (d : ℕ)
    (hp : p.totalDegree ≤ d) (ht : homogeneousComponent d p = 0) :
    p = 0 ∨ p.totalDegree < d := by
  classical
  have hs (a : σ →₀ ℕ) (ha : a ∈ p.support) : a.degree < d := by
    have hle : a.degree ≤ d := (le_totalDegree ha).trans hp
    apply lt_of_le_of_ne hle
    intro he
    have hh := congrArg (fun q : MvPolynomial σ K => q.coeff a) ht
    rw [coeff_homogeneousComponent, if_pos he, MvPolynomial.coeff_zero] at hh
    exact (mem_support_iff.mp ha) hh
  by_cases hd : d = 0
  · left
    apply MvPolynomial.ext
    intro a
    rw [MvPolynomial.coeff_zero]
    by_contra ha
    have := hs a (mem_support_iff.mpr ha)
    omega
  · right
    rw [totalDegree, Finset.sup_lt_iff (Nat.pos_of_ne_zero hd)]
    exact hs

/-- A polynomial algebra homomorphism onto a subalgebra is surjective if every
highest homogeneous component can be lifted without increasing degree. This is
pure degree induction; applications must construct the lifts separately. -/
theorem algHom_surjective_of_top_lifts (S : Subalgebra K (MvPolynomial σ K))
    (f : A →ₐ[K] S)
    (hlift : ∀ p : S, ∃ a : A,
      (f a : MvPolynomial σ K).totalDegree ≤ (p : MvPolynomial σ K).totalDegree ∧
      homogeneousComponent (p : MvPolynomial σ K).totalDegree (f a : MvPolynomial σ K) =
      homogeneousComponent (p : MvPolynomial σ K).totalDegree (p : MvPolynomial σ K)) :
    Function.Surjective f := by
  intro p
  induction hn : (p : MvPolynomial σ K).totalDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    obtain ⟨a,ha,hat⟩ := hlift p
    let r : S := p - f a
    have hrle : (r : MvPolynomial σ K).totalDegree ≤ n := by
      exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
    have hrt : homogeneousComponent n (r : MvPolynomial σ K) = 0 := by
      change homogeneousComponent n ((p : MvPolynomial σ K) - (f a : MvPolynomial σ K)) = 0
      rw [map_sub, ← hn, hat, sub_self]
    rcases eq_zero_or_totalDegree_lt_of_top_zero (r : MvPolynomial σ K) n hrle hrt with hz | hlt
    · refine ⟨a, ?_⟩
      have hr : r = 0 := Subtype.ext hz
      exact (sub_eq_zero.mp hr).symm
    · obtain ⟨b,hb⟩ := ih (r : MvPolynomial σ K).totalDegree hlt r rfl
      refine ⟨a+b, ?_⟩
      rw [map_add, hb]
      dsimp [r]
      abel

end BGG.Center


