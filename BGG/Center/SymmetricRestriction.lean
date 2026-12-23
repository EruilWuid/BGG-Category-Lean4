import BGG.Center.RestrictionInjective
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.Algebra.Lie.AdjointAction.Basic

/-! Polynomial adjoint derivations and injectivity of Cartan restriction on invariants. -/
noncomputable section
namespace BGG.Center
open Module MvPolynomial

section Transport
variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]
/-- Transport a derivation through an algebra equivalence. -/
def conjugateDerivation (e : A ≃ₐ[K] B) (D : Derivation K A A) : Derivation K B B where
  toLinearMap := e.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [D.leibniz, smul_eq_mul]
@[simp] theorem conjugateDerivation_apply (e : A ≃ₐ[K] B) (D : Derivation K A A) (p : B) :
    conjugateDerivation e D p = e (D (e.symm p)) := rfl
end Transport

section Generators
variable {K L I : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
/-- Linear degree-one coordinates associated to a basis. -/
def generatorPolynomial (b : Basis I K L) : L →ₗ[K] MvPolynomial I K := b.constr K X
@[simp] theorem generatorPolynomial_basis (b : Basis I K L) (i : I) :
    generatorPolynomial b (b i) = X i := b.constr_basis _ _ _

theorem generatorPolynomial_injective [Nontrivial K] (b : Basis I K L) :
    Function.Injective (generatorPolynomial b) :=
  b.injective_constr_of_linearIndependent (MvPolynomial.linearIndependent_X I K)

/-- The adjoint Lie action on the symmetric algebra, in polynomial coordinates. -/
def adjointPolynomial (b : Basis I K L) (x : L) :
    Derivation K (MvPolynomial I K) (MvPolynomial I K) :=
  MvPolynomial.mkDerivation K (fun i => generatorPolynomial b ⁅x,b i⁆)
@[simp] theorem adjointPolynomial_X (b : Basis I K L) (x : L) (i : I) :
    adjointPolynomial b x (X i) = generatorPolynomial b ⁅x,b i⁆ :=
  MvPolynomial.mkDerivation_X _ _ _

theorem adjointPolynomial_generator (b : Basis I K L) (x y : L) :
    adjointPolynomial b x (generatorPolynomial b y) = generatorPolynomial b ⁅x,y⁆ := by
  have he : (adjointPolynomial b x).toLinearMap.comp (generatorPolynomial b) =
      (generatorPolynomial b).comp (LieAlgebra.ad K L x) := by
    apply b.ext
    intro i
    simp
  exact LinearMap.congr_fun he y
end Generators

section Split
variable {K L C N H : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup H] [Module K H]

/-- Roots are the outer variables; Cartan variables are coefficients. -/
def splitPolynomialEquiv : MvPolynomial (C ⊕ N) K ≃ₐ[K] MvPolynomial N (MvPolynomial C K) :=
  (MvPolynomial.renameEquiv K (Equiv.sumComm C N)).trans (MvPolynomial.sumAlgEquiv K N C)
@[simp] theorem splitPolynomialEquiv_X_cartan (i : C) :
    splitPolynomialEquiv (K:=K) (C:=C) (N:=N) (X (Sum.inl i)) = MvPolynomial.C (X i) := by
  simp [splitPolynomialEquiv]
@[simp] theorem splitPolynomialEquiv_X_root (i : N) :
    splitPolynomialEquiv (K:=K) (C:=C) (N:=N) (X (Sum.inr i)) = X i := by
  simp [splitPolynomialEquiv]

/-- Set all root variables to zero. -/
def cartanRestriction : MvPolynomial (C ⊕ N) K →ₐ[K] MvPolynomial C K :=
  MvPolynomial.aeval (Sum.elim X (fun _ => 0))

theorem splitPolynomialEquiv_constantCoeff (p : MvPolynomial (C ⊕ N) K) :
    (splitPolynomialEquiv p).coeff 0 = cartanRestriction p := by
  change constantCoeff (splitPolynomialEquiv p) = cartanRestriction p
  induction p using MvPolynomial.induction_on with
  | C r => simp [splitPolynomialEquiv, cartanRestriction]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i <;> simp [map_mul, hp, cartanRestriction]

theorem cartanRestriction_generator (b : Basis (C ⊕ N) K L) (bH : Basis C K H)
    (π : L →ₗ[K] H) (hC : ∀ i, π (b (Sum.inl i)) = bH i)
    (hN : ∀ i, π (b (Sum.inr i)) = 0) (y : L) :
    cartanRestriction (generatorPolynomial b y) = bH.constr K X (π y) := by
  have he : (cartanRestriction (K:=K) (C:=C) (N:=N)).toLinearMap.comp
      (generatorPolynomial b) = (bH.constr K X).comp π := by
    apply b.ext
    intro i
    cases i with
    | inl i => simp [cartanRestriction, hC]
    | inr i => simp [cartanRestriction, hN]
  exact LinearMap.congr_fun he y

/-- The elementary restriction-injectivity theorem in Lie-algebra coordinates.
Its hypotheses specify a split basis and the Cartan components of opposite-root
brackets, rather than assuming any Harish-Chandra or Chevalley theorem. -/
theorem cartanRestriction_injective_on_adjoint_invariants [DecidableEq N]
    (b : Basis (C ⊕ N) K L) (bH : Basis C K H) (π : L →ₗ[K] H)
    (hC : ∀ i, π (b (Sum.inl i)) = bH i) (hN : ∀ i, π (b (Sum.inr i)) = 0)
    (opposite : N → L) (coroot : N → H) (hc : ∀ i, coroot i ≠ 0)
    (hbr : ∀ i j, π ⁅opposite i,b (Sum.inr j)⁆ = if i=j then coroot i else 0)
    (p : MvPolynomial (C ⊕ N) K) (hp : cartanRestriction p = 0)
    (hinv : ∀ x, adjointPolynomial b x p = 0) : p = 0 := by
  classical
  let e := splitPolynomialEquiv (K:=K) (C:=C) (N:=N)
  let D (i : N) := (conjugateDerivation e (adjointPolynomial b (opposite i))).restrictScalars ℤ
  let c (i : N) : MvPolynomial C K := bH.constr K X (coroot i)
  have hc' (i : N) : c i ≠ 0 := by
    exact fun h => hc i ((bH.injective_constr_of_linearIndependent (MvPolynomial.linearIndependent_X C K))
      (by simpa [c] using h))
  have hDX (i j : N) : (D i (X j)).coeff 0 = if i=j then c i else 0 := by
    have heX : e.symm (X j) = X (Sum.inr j) := by
      apply e.injective
      simp [e]
    change (e (adjointPolynomial b (opposite i) (e.symm (X j)))).coeff 0 = _
    rw [heX, adjointPolynomial_X]
    rw [splitPolynomialEquiv_constantCoeff, cartanRestriction_generator b bH π hC hN, hbr]
    split_ifs <;> simp_all [c]
  have hz : e p = 0 := eq_zero_of_derivations_of_restriction_zero D c hc' hDX (e p)
    (by rw [splitPolynomialEquiv_constantCoeff, hp]) (fun i => by
      change e (adjointPolynomial b (opposite i) (e.symm (e p))) = 0
      rw [e.symm_apply_apply, hinv, map_zero])
  exact e.injective (by simpa using hz)
end Split
end BGG.Center



