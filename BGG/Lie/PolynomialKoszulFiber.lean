import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Fin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-! Signed Koszul boundaries in the squarefree exterior coordinates of a polynomial multidegree. -/
noncomputable section
namespace BGG.PolynomialKoszulFiber

/-- Subsets of the ordered active variables, recorded from the first variable onward. -/
@[reducible] def Face : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Face n

/-- Exterior degree of a squarefree face. -/
def degree : {n : ℕ} → Face n → ℕ
  | 0, _ => 0
  | _+1, (false, s) => degree s
  | _+1, (true, s) => degree s + 1

/-- Test whether an ordered exterior generator occurs in the face. -/
def bit : {n : ℕ} → Face n → Fin n → Bool
  | 0, _, i => Fin.elim0 i
  | _+1, (b, s), i => Fin.cases b (bit s) i

variable (R : Type*) [CommRing R]

/-- The signed deletion boundary, acting on coefficient arrays indexed by subsets. -/
def boundary : (n : ℕ) → (Face n → R) →ₗ[R] (Face n → R)
  | 0 => 0
  | n+1 => {
    toFun := fun a s => match s with
      | (false, t) => boundary n (fun u => a (false, u)) t + a (true, t)
      | (true, t) => - boundary n (fun u => a (true, u)) t
    map_add' := by
      intro a b
      funext s
      obtain ⟨i, t⟩ := s
      cases i <;> simp only [Pi.add_apply] <;>
        change _ = _ <;>
        simp only [show (fun u => a (false, u) + b (false, u)) =
          (fun u => a (false, u)) + (fun u => b (false, u)) from rfl,
          show (fun u => a (true, u) + b (true, u)) =
          (fun u => a (true, u)) + (fun u => b (true, u)) from rfl,
          map_add, Pi.add_apply] <;> abel
    map_smul' := by
      intro c a
      funext s
      obtain ⟨i, t⟩ := s
      cases i <;> simp only [Pi.smul_apply, RingHom.id_apply] <;>
        simp only [show (fun u => c • a (false, u)) = c • (fun u => a (false, u)) from rfl,
          show (fun u => c • a (true, u)) = c • (fun u => a (true, u)) from rfl,
          map_smul, Pi.smul_apply, RingHom.id_apply, smul_neg, smul_add] }

/-- Insert the first active generator when it is absent. -/
def insertHead (n : ℕ) : (Face (n+1) → R) →ₗ[R] (Face (n+1) → R) where
  toFun a s := if s.1 then a (false, s.2) else 0
  map_add' a b := by funext s; obtain ⟨i,t⟩ := s; cases i <;> simp
  map_smul' c a := by funext s; obtain ⟨i,t⟩ := s; cases i <;> simp

/-- The signed deletion boundary squares to zero, including the empty active set. -/
theorem boundary_squared (n : ℕ) (a : Face n → R) :
    boundary R n (boundary R n a) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let d := boundary R n
    let b : Face n → R := fun u => a (false,u)
    let c : Face n → R := fun u => a (true,u)
    funext s
    obtain ⟨i,t⟩ := s
    cases i
    · change d (d b + c) t + -(d c t) = 0
      rw [map_add, Pi.add_apply, show d (d b) = 0 from ih b]
      simp
    · change -(d (-(d c)) t) = 0
      rw [map_neg, show d (d c) = 0 from ih c]
      simp

/-- On every nonempty active set, deletion and insertion anticommute to the identity. -/
theorem contraction (n : ℕ) (a : Face (n+1) → R) :
    boundary R (n+1) (insertHead R n a) + insertHead R n (boundary R (n+1) a) = a := by
  funext s
  obtain ⟨i,t⟩ := s
  cases i
  · change boundary R n 0 t + a (false,t) + 0 = a (false,t)
    simp
  · change -(boundary R n (fun u => a (false,u)) t) +
        (boundary R n (fun u => a (false,u)) t + a (true,t)) = a (true,t)
    abel

/-- The homotopy raises exterior degree on coefficient arrays supported in a single degree. -/
theorem insertHead_degree (n q : ℕ) (a : Face (n+1) → R)
    (ha : ∀ s, degree s ≠ q → a s = 0) (s : Face (n+1)) (hs : degree s ≠ q+1) :
    insertHead R n a s = 0 := by
  obtain ⟨i,t⟩ := s
  cases i
  · rfl
  · exact ha (false,t) (fun h => hs (congrArg (· + 1) h))

/-- Every homogeneous cycle in a positive multidegree has an explicit homogeneous primitive. -/
theorem exact_in_degree (n q : ℕ) (a : Face (n+1) → R)
    (ha : ∀ s, degree s ≠ q → a s = 0) (hz : boundary R (n+1) a = 0) :
    ∃ b : Face (n+1) → R, (∀ s, degree s ≠ q+1 → b s = 0) ∧ boundary R (n+1) b = a := by
  refine ⟨insertHead R n a, insertHead_degree R n q a ha, ?_⟩
  simpa only [hz, map_zero, add_zero] using contraction R n a

/-- Polynomial exponents complementary to the squarefree exterior bits in multidegree alpha. -/
def exponent {n : ℕ} (α : Fin n → ℕ) (s : Fin n → Bool) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => α i - if s i then 1 else 0)

/-- Deleting an exterior generator multiplies the complementary polynomial monomial by its variable. -/
theorem X_mul_face_monomial {n : ℕ} (α : Fin n → ℕ) (s : Face n) (i : Fin n)
    (hi : bit s i = true) (hα : 0 < α i) (r : R) :
    MvPolynomial.X i * MvPolynomial.monomial (exponent α (bit s)) r =
      MvPolynomial.monomial (exponent α (Function.update (bit s) i false)) r := by
  classical
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have h : Finsupp.single i 1 + exponent α (bit s) =
      exponent α (Function.update (bit s) i false) := by
    apply Finsupp.ext
    intro j
    by_cases hj : j = i
    · subst j
      simp [exponent, hi] <;> omega
    · simp [exponent, Finsupp.single_eq_of_ne hj, Function.update_of_ne hj]
  rw [h]
end BGG.PolynomialKoszulFiber
