import BGG.Weight.WeylCoinvariantHomogeneous
import BGG.Weight.WeylSchubertPolynomials

/-! The actual divided differences lower the homogeneous polynomial degree. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open MvPolynomial Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "PolyGrade" => homogeneousSubmodule Δ.support K
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

/-- The simple reflection commutes with homogeneous projection. -/
theorem reflect_homogeneousComponent (i : Δ.support) (n : ℕ) (p : A) :
    reflect H Δ i (homogeneousComponent n p) = homogeneousComponent n (reflect H Δ i p) :=
  (weylAlgebraAction_homogeneousComponent H Δ (weylSimple H Δ i) n p).symm

private theorem homogeneousComponent_line_mul (i : Δ.support) (n : ℕ) (p : A) :
    homogeneousComponent (1+n) (line H Δ i*p) = line H Δ i*homogeneousComponent n p := by
  have h : line H Δ i ∈ PolyGrade 1 :=
    basisLinearPolynomial_homogeneous (cartanBasis H Δ) ((rootSystem H).coroot i)
  have hh := DirectSum.coe_decompose_mul_add_of_left_mem PolyGrade (j := n) (b := p) h
  have hd (q : A) (k : ℕ) : ((DirectSum.decompose PolyGrade q) k).val = homogeneousComponent k q :=
    MvPolynomial.decomposition.decompose'_apply q k
  exact (hd _ _).symm.trans (hh.trans (congrArg (line H Δ i * ·) (hd _ _)))

/-- Taking a divided difference and then projecting to degree $n$ is the
same as first projecting to degree $n+1$. -/
theorem dividedDifference_homogeneousComponent (i : Δ.support) (n : ℕ) (p : A) :
    dividedDifference H Δ i (homogeneousComponent (n+1) p) =
      homogeneousComponent n (dividedDifference H Δ i p) := by
  apply mul_left_cancel₀ (line_ne_zero H Δ i)
  rw [line_mul_dividedDifference,← homogeneousComponent_line_mul,line_mul_dividedDifference,
    map_sub,reflect_homogeneousComponent,add_comm 1 n]

/-- The homogeneous degree drop along a word is its actual number of simple factors. -/
theorem dividedDifferenceWord_homogeneousComponent (w : List Δ.support) (n : ℕ) (p : A) :
    dividedDifferenceWord H Δ w (homogeneousComponent (n+w.length) p) =
      homogeneousComponent n (dividedDifferenceWord H Δ w p) := by
  induction w generalizing n with
  | nil => rfl
  | cons i w ih =>
    have h : n + (i::w).length = (n+1)+w.length := by simp; omega
    rw [h,dividedDifferenceWord_cons,dividedDifferenceWord_cons,ih (n+1),
      dividedDifference_homogeneousComponent]

/-- A Weyl divided difference moves homogeneous projection by the length of its label. -/
theorem weylDividedDifference_homogeneousComponent (w : W) (n : ℕ) (p : A) :
    weylDividedDifference H Δ w (homogeneousComponent (n+weylLength H Δ w) p) =
      homogeneousComponent n (weylDividedDifference H Δ w p) := by
  obtain ⟨w',hw',rfl⟩ := exists_weylReduced H Δ w
  rw [weylDividedDifference_eq_word H Δ w' hw',show weylLength H Δ (weylWord H Δ w') = w'.length from hw']
  exact dividedDifferenceWord_homogeneousComponent H Δ w' n p

end BGG.Center.WeylReflectionPolynomial
