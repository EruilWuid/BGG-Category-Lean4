import BGG.Weight.WeylDividedDifference
import BGG.Weight.WeylDihedralReduced

/-! Divided differences on words and their commutation with a linear Cartan polynomial. -/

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
local notation "∂[" i "]" => dividedDifference H Δ i

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

/-- A simple divided difference on a linear generator is its simple root evaluation. -/
theorem dividedDifference_generator (i : Δ.support) (h : H) :
    ∂[i] (ℓ h) = MvPolynomial.C ((Φ).root i h) := by
  apply mul_left_cancel₀ (line_ne_zero H Δ i)
  rw [line_mul_dividedDifference,reflect_generator,sub_sub_cancel]
  rw [Algebra.smul_def,mul_comm]
  rfl

/-- The operation corresponding to a word acts in the order of the word product. -/
def dividedDifferenceWord : List Δ.support → A →ₗ[K] A
  | [] => LinearMap.id
  | i :: a => (∂[i]).comp (dividedDifferenceWord a)

@[simp] theorem dividedDifferenceWord_nil (p : A) : dividedDifferenceWord H Δ [] p = p := rfl

@[simp] theorem dividedDifferenceWord_cons (i : Δ.support) (a : List Δ.support) (p : A) :
    dividedDifferenceWord H Δ (i::a) p = ∂[i] (dividedDifferenceWord H Δ a p) := rfl

theorem dividedDifferenceWord_append (a b : List Δ.support) (p : A) :
    dividedDifferenceWord H Δ (a++b) p = dividedDifferenceWord H Δ a (dividedDifferenceWord H Δ b p) := by
  induction a with
  | nil => rfl
  | cons i a ih => rw [List.cons_append,dividedDifferenceWord_cons,dividedDifferenceWord_cons,ih]

/-- Adjacent equal labels annihilate every input. -/
theorem dividedDifferenceWord_repeat (a b : List Δ.support) (i : Δ.support) (p : A) :
    dividedDifferenceWord H Δ (a ++ i :: i :: b) p = 0 := by
  rw [dividedDifferenceWord_append,dividedDifferenceWord_cons,dividedDifferenceWord_cons,
    dividedDifference_squared,map_zero]

theorem dividedDifferenceWord_one (a : List Δ.support) (ha : a ≠ []) : dividedDifferenceWord H Δ a 1 = 0 := by
  have h (i : Δ.support) : ∂[i] (1 : A) = 0 := (dividedDifference_eq_zero_iff H Δ i _).mpr (map_one _)
  induction a with
  | nil => exact False.elim (ha rfl)
  | cons i a ih =>
    cases a with
    | nil => exact h i
    | cons j a => rw [dividedDifferenceWord_cons,ih (List.cons_ne_nil _ _),map_zero]

/-- The usual simple linear reflection on the Cartan. -/
def cartanStep (i : Δ.support) (h : H) : H := h - (Φ).root i h • (Φ).coroot i

/-- Product of the simple linear Cartan operators in a prescribed word. -/
def cartanWord : List Δ.support → H → H
  | [], h => h
  | i::a, h => cartanStep H Δ i (cartanWord a h)

theorem cartanWord_append (a b : List Δ.support) (h : H) :
    cartanWord H Δ (a++b) h = cartanWord H Δ a (cartanWord H Δ b h) := by
  induction a with
  | nil => rfl
  | cons i a ih => exact congrArg (cartanStep H Δ i) ih

/-- The word action on a linear polynomial is the Cartan word action on its generator. -/
theorem action_generator_word (a : List Δ.support) (h : H) :
    action H Δ (weylWord H Δ a) (ℓ h) = ℓ (cartanWord H Δ a h) := by
  induction a with
  | nil => rw [weylWord_nil,map_one]; rfl
  | cons i a ih =>
    rw [weylWord_cons,map_mul,Module.End.mul_apply,ih]
    change reflect H Δ i (ℓ (cartanWord H Δ a h)) = ℓ (cartanStep H Δ i (cartanWord H Δ a h))
    rw [reflect_generator,cartanStep,map_sub,map_smul]
    rfl

/-- The Cartan action of the word is paired with the inverse native Weyl root permutation. -/
theorem root_cartanWord (a : List Δ.support) (h : H) (r : H.root) :
    (Φ).root r (cartanWord H Δ a h) =
      (Φ).root ((Φ).weylGroupToPerm (weylWord H Δ a)⁻¹ r) h := by
  induction a generalizing r with
  | nil => simp [cartanWord,weylWord_nil]
  | cons i a ih =>
    have hs (v : H) : (Φ).root r (cartanStep H Δ i v) = (Φ).root ((Φ).reflectionPerm i r) v := by
      rw [cartanStep,map_sub,map_smul,(Φ).root_reflectionPerm,(Φ).reflection_apply]
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
      rw [mul_comm] <;> rfl
    rw [cartanWord,hs,ih,weylWord_cons,mul_inv_rev,weylSimple_inv,map_mul]
    rfl

end BGG.Center.WeylReflectionPolynomial
