import BGG.Weight.WeylDividedDifferenceWords

/-! The two endpoint terms in an alternating divided-difference commutator. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight CoxeterSystem WeylDimensionAlternant

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "Φ" => rootSystem H
local notation "ℓ" => cartanPolynomialGenerator H Δ
local notation "D" => dividedDifferenceWord H Δ
local notation "T" => cartanWord H Δ
local notation "∂[" i "]" => dividedDifference H Δ i

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

/-- The twisted Leibniz rule for multiplication by a linear Cartan generator. -/
theorem dividedDifference_generator_mul (i : Δ.support) (h : H) (p : A) :
    ∂[i] (ℓ h * p) = ℓ (cartanStep H Δ i h) * ∂[i] p + (Φ).root i h • p := by
  rw [dividedDifference_mul,dividedDifference_generator,reflect_generator,cartanStep,map_sub,map_smul]
  rw [add_comm]
  have hc : MvPolynomial.C ((Φ).root i h) * p = (Φ).root i h • p :=
    (Algebra.smul_def ((Φ).root i h) p).symm
  rw [hc]
  rfl

/-- Each alternating word of length at least two has exactly its two endpoint deletion terms
in the commutator with multiplication by a linear generator. -/
theorem alternating_dividedDifference_generator_mul (i j : Δ.support) (n : ℕ) (h : H) (p : A) :
    let a := alternatingWord i j (n+2)
    let t := alternatingWord i j (n+1)
    let s := alternatingWord j i (n+1)
    let k := if Even (n+1) then j else i
    D a (ℓ h * p) = ℓ (T a h) * D a p + (Φ).root k (T t h) • D t p + (Φ).root j h • D s p := by
  induction n with
  | zero =>
    have h₁ : alternatingWord i j 2 = [i,j] := by simp [alternatingWord]
    have h₂ : alternatingWord i j 1 = [j] := rfl
    have h₃ : alternatingWord j i 1 = [i] := rfl
    simp only [h₁,h₂,h₃,dividedDifferenceWord_cons,dividedDifferenceWord_nil,cartanWord,
      Nat.zero_add,Nat.not_even_one,ite_false,dividedDifference_generator_mul,map_add,map_smul]
  | succ n ih =>
    let k := if Even (n+2) then j else i
    let a := alternatingWord i j (n+2)
    let t := alternatingWord i j (n+1)
    let s := alternatingWord j i (n+1)
    have ha : alternatingWord i j (n+3) = k::a := alternatingWord_succ' i j (n+2)
    have ht : t = k::alternatingWord i j n := by
      have hs : Even (n+2) ↔ Even n := by simp [Nat.even_add]
      change alternatingWord i j (n+1) = (if Even (n+2) then j else i)::alternatingWord i j n
      simpa only [hs] using alternatingWord_succ' i j n
    have hs : alternatingWord j i (n+2) = k::s := by
      rw [alternatingWord_succ']
      simp [k,s,Nat.even_add_one, -Nat.not_even_iff_odd]
    change D (alternatingWord i j (n+3)) (ℓ h * p) =
      ℓ (T (alternatingWord i j (n+3)) h) * D (alternatingWord i j (n+3)) p +
        (Φ).root k (T a h) • D a p + (Φ).root j h • D (alternatingWord j i (n+2)) p
    rw [ha,hs,dividedDifferenceWord_cons,ih]
    simp only [map_add,map_smul,dividedDifference_generator_mul,dividedDifferenceWord_cons,cartanWord]
    have hz : ∂[k] (D t p) = 0 := by
      rw [ht,dividedDifferenceWord_cons,dividedDifference_squared]
    rw [show alternatingWord i j (n+1) = t from rfl,hz,smul_zero,add_zero]

end BGG.Center.WeylReflectionPolynomial
