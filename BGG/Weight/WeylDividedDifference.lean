import BGG.Weight.WeylReflectionFree

/-! Divided differences for the actual polynomial reflection representation. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open MvPolynomial Module LieAlgebra.IsKilling BGG.Lie.RootTriangular

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (i : Δ.support)

local notation "A" => MvPolynomial Δ.support K
local notation "S" => fixed H Δ i

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- The simple divided difference is twice the odd coordinate in the rank-two decomposition. -/
def dividedDifference : A →ₗ[K] A :=
  (2:K) • (((Subalgebra.val S).toLinearMap.comp (LinearMap.snd K S S)).comp
    (((fixedPairEquiv H Δ i).symm).restrictScalars K).toLinearMap)

/-- Multiplying by the coroot line gives the actual reflection numerator. -/
theorem line_mul_dividedDifference (p : A) :
    line H Δ i * dividedDifference H Δ i p = p - reflect H Δ i p := by
  let a := ((fixedPairEquiv H Δ i).symm p).1
  let b := ((fixedPairEquiv H Δ i).symm p).2
  have h : a.val + line H Δ i*b.val = p := (fixedPairEquiv H Δ i).apply_symm_apply p
  have hs := congrArg (reflect H Δ i) h
  rw [map_add,map_mul,reflect_line,show reflect H Δ i a.val = a.val from a.property,
    show reflect H Δ i b.val = b.val from b.property] at hs
  change line H Δ i * ((2:K) • b.val) = p - reflect H Δ i p
  rw [Algebra.smul_def, map_ofNat]
  linear_combination h - hs

/-- A simple divided difference is invariant under the corresponding reflection. -/
theorem reflect_dividedDifference (p : A) :
    reflect H Δ i (dividedDifference H Δ i p) = dividedDifference H Δ i p := by
  let b := ((fixedPairEquiv H Δ i).symm p).2
  change reflect H Δ i ((2:K) • b.val) = (2:K) • b.val
  rw [map_smul,show reflect H Δ i b.val = b.val from b.property]

/-- The kernel of the simple divided difference is the actual invariant subalgebra. -/
theorem dividedDifference_eq_zero_iff (p : A) :
    dividedDifference H Δ i p = 0 ↔ reflect H Δ i p = p := by
  have h := line_mul_dividedDifference H Δ i p
  constructor
  · intro hz
    rw [hz,mul_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  · intro hp
    rw [hp,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (line_ne_zero H Δ i)

/-- The simple divided difference squares to zero. -/
theorem dividedDifference_squared (p : A) :
    dividedDifference H Δ i (dividedDifference H Δ i p) = 0 :=
  (dividedDifference_eq_zero_iff H Δ i _).mpr (reflect_dividedDifference H Δ i p)

/-- The actual simple divided difference satisfies the twisted Leibniz rule. -/
theorem dividedDifference_mul (p q : A) :
    dividedDifference H Δ i (p*q) =
      dividedDifference H Δ i p*q + reflect H Δ i p*dividedDifference H Δ i q := by
  apply mul_left_cancel₀ (line_ne_zero H Δ i)
  rw [mul_add,← mul_assoc (line H Δ i) (dividedDifference H Δ i p) q]
  rw [mul_left_comm (line H Δ i) (reflect H Δ i p)]
  rw [line_mul_dividedDifference,line_mul_dividedDifference,line_mul_dividedDifference,map_mul]
  ring

end BGG.Center.WeylReflectionPolynomial

