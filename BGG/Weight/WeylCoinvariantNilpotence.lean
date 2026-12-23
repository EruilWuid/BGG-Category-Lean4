import BGG.Jantzen.UniversalCentralGraph
import BGG.Weight.WeylGraphSpecialization
import Mathlib.RingTheory.Noetherian.Nilpotent

/-! The augmentation ideal of the actual coinvariant algebra is nilpotent. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "Cₒ" => CoinvariantAlgebra H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "J" => polynomialAugmentationIdeal H Δ
local notation "I" => coinvariantIdeal H Δ
local notation "F" => weylAlgebraAction H Δ
local notation "ε" => polynomialAugmentation H Δ
local notation "Q" => Ideal.Quotient.mk (I)

attribute [local instance] finiteWeyl fintypeWeyl
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem coinvariantIdeal_le_origin : I ≤ J := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  exact hx

/-- The coinvariant quotient retains evaluation at the origin, since the ideal of invariants vanishes there. -/
def coinvariantAugmentation : Cₒ →ₐ[K] K :=
  Ideal.Quotient.liftₐ (I) (ε) (fun _ h => coinvariantIdeal_le_origin H Δ h)

theorem coinvariantAugmentation_mk (p : A) : coinvariantAugmentation H Δ (Q p) = ε p := rfl

def coinvariantAugmentationIdeal : Ideal Cₒ := RingHom.ker (coinvariantAugmentation H Δ).toRingHom

theorem coinvariant_mk_invariant_eq_scalar (p : A) (hp : p ∈ ordinaryInvariants H Δ) :
    Q p = algebraMap K Cₒ (ε p) := by
  have h : p - algebraMap K A (ε p) ∈ ordinaryInvariants H Δ :=
    (ordinaryInvariants H Δ).sub_mem hp ((ordinaryInvariants H Δ).algebraMap_mem _)
  let x : ordinaryInvariants H Δ := ⟨p - algebraMap K A (ε p),h⟩
  have hx : x ∈ invariantAugmentationIdeal H Δ := by
    change ε (p - algebraMap K A (ε p)) = 0
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
  have he : p - algebraMap K A (ε p) ∈ (I) := Ideal.mem_map_of_mem (algebraMap _ A) hx
  have hq : Q (p - algebraMap K A (ε p)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
  rw [map_sub] at hq
  exact sub_eq_zero.mp hq

/-- The monic polynomial whose roots are the Weyl translates of the given polynomial. -/
def orbitPolynomial (p : A) : Polynomial A :=
  ∏ w : W, (Polynomial.X - Polynomial.C (F w p))

theorem orbitPolynomial_coeff_invariants (p : A) (n : ℕ) :
    (orbitPolynomial H Δ p).coeff n ∈ ordinaryInvariants H Δ := by
  apply (mem_ordinaryInvariants_iff_weyl H Δ _).mpr
  intro v
  have he : (orbitPolynomial H Δ p).map (F v).toRingHom = orbitPolynomial H Δ p := by
    change (∏ w : W, (Polynomial.X - Polynomial.C (F w p))).map (F v).toRingHom = _
    rw [Polynomial.map_prod]
    have hh (w : W) : (Polynomial.X - Polynomial.C (F w p)).map (F v).toRingHom =
        Polynomial.X - Polynomial.C (F (v*w) p) := by
      rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
      change Polynomial.X - Polynomial.C (F v (F w p)) = _
      rw [weylAlgebraAction_mul]
    simp only [hh]
    exact (Fintype.prod_equiv (Equiv.mulLeft v) (fun w => Polynomial.X - Polynomial.C (F (v*w) p))
      (fun w => Polynomial.X - Polynomial.C (F w p)) (fun _ => rfl))
  have h := congrArg (fun q : Polynomial A => q.coeff n) he
  rw [Polynomial.coeff_map] at h
  exact h

theorem orbitPolynomial_map_augmentation (p : A) (hp : p ∈ J) :
    (orbitPolynomial H Δ p).map (ε).toRingHom = Polynomial.X^Fintype.card W := by
  have h (w : W) : ε (F w p) = 0 := by
    change Jantzen.UniversalVerma.parameterEvaluation H Δ (0 : H →ₗ[K] K) (F w p) = 0
    rw [Jantzen.UniversalVerma.parameterEvaluation_weylAction,map_zero]
    exact hp
  have hz (w : W) : (ε).toRingHom (F w p) = 0 := h w
  rw [orbitPolynomial,Polynomial.map_prod]
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,hz,
    Polynomial.C_0,sub_zero,Finset.prod_const,Finset.card_univ]

theorem orbitPolynomial_map_coinvariant (p : A) (hp : p ∈ J) :
    (orbitPolynomial H Δ p).map (Q) = Polynomial.X^Fintype.card W := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map,coinvariant_mk_invariant_eq_scalar H Δ _ (orbitPolynomial_coeff_invariants H Δ p n)]
  have he := congrArg (fun q : Polynomial K => q.coeff n) (orbitPolynomial_map_augmentation H Δ p hp)
  rw [Polynomial.coeff_map] at he
  change ε ((orbitPolynomial H Δ p).coeff n) = (Polynomial.X^Fintype.card W).coeff n at he
  rw [he,← Polynomial.coeff_map]
  simp only [Polynomial.map_pow,Polynomial.map_X]

/-- All zero-constant polynomials become nilpotent in the actual coinvariant algebra. -/
theorem coinvariant_mk_pow_card_eq_zero (p : A) (hp : p ∈ J) : (Q p)^Fintype.card W = 0 := by
  have he : (orbitPolynomial H Δ p).eval p = 0 := by
    change Polynomial.evalRingHom p (∏ w : W, (Polynomial.X - Polynomial.C (F w p))) = 0
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1:W))
    rw [map_sub]
    change Polynomial.eval p Polynomial.X - Polynomial.eval p (Polynomial.C (F (1:W) p)) = 0
    rw [Polynomial.eval_X,Polynomial.eval_C,weylAlgebraAction_one,sub_self]
  have h := Polynomial.eval_map_apply (p := orbitPolynomial H Δ p) (Q) p
  rw [orbitPolynomial_map_coinvariant H Δ p hp,he,map_zero,Polynomial.eval_pow,Polynomial.eval_X] at h
  exact h

/-- The augmentation ideal is nilpotent in the finite actual coinvariant algebra. -/
theorem isNilpotent_coinvariantAugmentationIdeal : IsNilpotent (coinvariantAugmentationIdeal H Δ) := by
  letI : Module.Finite K Cₒ := Module.Finite.of_basis (coinvariantBasis H Δ)
  letI : IsNoetherianRing Cₒ := IsNoetherianRing.of_finite K Cₒ
  apply (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).mpr
  intro x hx
  have hq : Function.Surjective (Q) := Ideal.Quotient.mk_surjective
  obtain ⟨p,rfl⟩ := hq x
  have hp : p ∈ J := by
    change coinvariantAugmentation H Δ (Q p) = 0 at hx
    rw [coinvariantAugmentation_mk] at hx
    exact hx
  exact mem_nilradical.mpr ⟨Fintype.card W,coinvariant_mk_pow_card_eq_zero H Δ p hp⟩

end BGG.Center.WeylReflectionPolynomial
