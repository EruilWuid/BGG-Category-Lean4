import BGG.Weight.WeylDimensionAlternant
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A simple reflection acts trivially on the polynomial quotient by its coroot line. -/
noncomputable section
namespace BGG.Center.WeylReflectionPolynomial
open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open WeylDimensionAlternant

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

def line (i : Δ.support) : MvPolynomial Δ.support K :=
  cartanPolynomialGenerator H Δ ((rootSystem H).coroot i)

def reflect (i : Δ.support) : MvPolynomial Δ.support K →ₐ[K] MvPolynomial Δ.support K :=
  linearPolynomialMap (cartanBasis H Δ)
    (ordinaryCartanAction H Δ (toSimple H Δ (weylSimple H Δ i)))

theorem reflect_involutive (i : Δ.support) : Function.Involutive (reflect H Δ i) := by
  intro p
  change action H Δ (weylSimple H Δ i) (action H Δ (weylSimple H Δ i) p) = p
  rw [← Module.End.mul_apply, ← map_mul, weylSimple_mul_self, map_one] <;> rfl

theorem reflect_generator (i : Δ.support) (h : H) :
    reflect H Δ i (cartanPolynomialGenerator H Δ h) =
      cartanPolynomialGenerator H Δ h - (rootSystem H).root i h • line H Δ i := by
  have hi : toSimple H Δ (weylSimple H Δ i) =
      ⟨RootPairing.Equiv.reflection (rootSystem H) i,
        Subgroup.subset_closure (Set.mem_range_self i)⟩ := Subtype.ext rfl
  change linearPolynomialMap (cartanBasis H Δ)
    (ordinaryCartanAction H Δ (toSimple H Δ (weylSimple H Δ i))) ((cartanBasis H Δ).constr K X h) = _
  rw [linearPolynomialMap_generator, hi, ordinaryCartanAction_simpleReflection, map_sub, map_smul]
  rfl

theorem reflect_line (i : Δ.support) : reflect H Δ i (line H Δ i) = -line H Δ i := by
  change reflect H Δ i (cartanPolynomialGenerator H Δ ((rootSystem H).coroot i)) = _
  have htwo : (rootSystem H).root i ((rootSystem H).coroot i) = 2 :=
    (rootSystem H).root_coroot_two i
  rw [reflect_generator, htwo, two_smul]
  change line H Δ i - (line H Δ i + line H Δ i) = _
  abel

theorem line_ne_zero (i : Δ.support) : line H Δ i ≠ 0 := by
  intro hz
  have h := congrArg (aeval (weightCoordinates H Δ ((rootSystem H).root i))) hz
  change aeval (weightCoordinates H Δ ((rootSystem H).root i))
    (cartanPolynomialGenerator H Δ ((rootSystem H).coroot i)) = _ at h
  rw [eval_cartanPolynomialGenerator,map_zero] at h
  exact two_ne_zero (((rootSystem H).root_coroot_two i).symm.trans h)

theorem line_dvd_sub_reflect (i : Δ.support) (p : MvPolynomial Δ.support K) :
    line H Δ i ∣ p - reflect H Δ i p := by
  let I : Ideal (MvPolynomial Δ.support K) := Ideal.span {line H Δ i}
  let q := Ideal.Quotient.mkₐ K I
  have hq : q (line H Δ i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hcomp : q.comp (reflect H Δ i) = q := by
    ext j : 1
    change q (reflect H Δ i (X j)) = q (X j)
    have hj : cartanPolynomialGenerator H Δ (cartanBasis H Δ j) = X j :=
      Basis.constr_basis (cartanBasis H Δ) K X j
    rw [← hj, reflect_generator, map_sub, map_smul, hq, smul_zero, sub_zero]
  have hp : q (reflect H Δ i p) = q p := DFunLike.congr_fun hcomp p
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (p - reflect H Δ i p) = 0
  rw [map_sub, hp, sub_self]

/-- Each simple coroot line divides the signed Weyl average. -/
theorem line_dvd_alternate (i : Δ.support) (p : MvPolynomial Δ.support K) :
    line H Δ i ∣ alternate H Δ p := by
  let a := alternate H Δ p
  have hr : reflect H Δ i a = -a := alternate_simple H Δ p i
  obtain ⟨t, ht⟩ := line_dvd_sub_reflect H Δ i a
  rw [hr, sub_neg_eq_add] at ht
  let c : MvPolynomial Δ.support K := C ((2 : K)⁻¹)
  have hc : c+c = 1 := by
    change C ((2 : K)⁻¹) + C ((2 : K)⁻¹) = 1
    rw [← map_add, show (2 : K)⁻¹ + (2 : K)⁻¹ = 1 by norm_num, map_one]
  refine ⟨c*t, ?_⟩
  calc
    a = (c+c)*a := by rw [hc,one_mul]
    _ = c*(a+a) := by ring
    _ = c*(line H Δ i*t) := by rw [ht]
    _ = _ := by ring

end BGG.Center.WeylReflectionPolynomial
