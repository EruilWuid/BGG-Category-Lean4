import BGG.Center.SymmetricRestriction
import BGG.Enveloping.FiltrationMultiplication
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The adjoint polynomial derivation preserves homogeneous degree. -/
noncomputable section
namespace BGG.Center
open Module MvPolynomial
variable {R L I : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Derivations preserving a submodule preserve all its multiplicative powers. -/
theorem derivation_preserves_submodule_powers {A : Type*} [CommRing A] [Algebra R A]
    (D : Derivation R A A) (S : Submodule R A)
    (hS : ∀ x ∈ S, D x ∈ S) (n : ℕ) : ∀ x ∈ S^n, D x ∈ S^n := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨r, rfl⟩ := hx
    simp [D.map_one_eq_zero]
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [D.leibniz]
      change a*D b + b*D a ∈ S^n*S
      apply Submodule.add_mem
      · exact Submodule.mul_mem_mul ha (hS b hb)
      · simpa only [mul_comm (D a) b] using Submodule.mul_mem_mul (ih a ha) hb
    · intro a b ha hb
      simpa only [map_add] using (S^n*S).add_mem ha hb

theorem generatorPolynomial_homogeneous (b : Basis I R L) (x : L) :
    IsHomogeneous (generatorPolynomial b x) 1 := by
  apply BGG.PBW.basis_map_mem b (generatorPolynomial b) (homogeneousSubmodule I R 1)
  intro i
  rw [generatorPolynomial_basis]
  exact isHomogeneous_X R i

theorem adjointPolynomial_preserves_homogeneous (b : Basis I R L) (x : L)
    {p : MvPolynomial I R} {n : ℕ} (hp : IsHomogeneous p n) :
    IsHomogeneous (adjointPolynomial b x p) n := by
  have hS : ∀ p ∈ homogeneousSubmodule I R 1,
      adjointPolynomial b x p ∈ homogeneousSubmodule I R 1 := by
    rw [homogeneousSubmodule_one_eq_span_X]
    intro p hp
    induction hp using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨i,rfl⟩ := hq
      rw [adjointPolynomial_X, ← homogeneousSubmodule_one_eq_span_X]
      exact generatorPolynomial_homogeneous b _
    | zero => simp
    | add p q hp hq ihp ihq => simpa only [map_add] using Submodule.add_mem _ ihp ihq
    | smul r p hp ih =>
      rw [(adjointPolynomial b x).map_smul]
      exact Submodule.smul_mem _ r ih
  have hh := derivation_preserves_submodule_powers (adjointPolynomial b x)
    (homogeneousSubmodule I R 1) hS n p
  rw [homogeneousSubmodule_one_pow] at hh
  exact hh hp

/-- Taking a homogeneous component commutes with the adjoint polynomial action. -/
theorem adjointPolynomial_homogeneousComponent (b : Basis I R L) (x : L)
    (n : ℕ) (p : MvPolynomial I R) :
    adjointPolynomial b x (homogeneousComponent n p) =
      homogeneousComponent n (adjointPolynomial b x p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial d r =>
    have hm := isHomogeneous_monomial (σ:=I) r (n:=d.degree) rfl
    rw [homogeneousComponent_of_mem hm,
      homogeneousComponent_of_mem (adjointPolynomial_preserves_homogeneous b x hm)]
    split_ifs <;> simp

end BGG.Center

