import BGG.Jantzen.CoefficientCentralPolynomial
import BGG.Center.TransposeProjection
import BGG.Center.Injective

/-! Central projections preserve the actual contravariant tensor pairings. -/

noncomputable section

namespace BGG.CoefficientEnveloping

open Module Polynomial MulOpposite LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L A : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Z" => Subalgebra.center K U
local notation "τ" => Chevalley.rootAntiInvolution H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

/-- The Chevalley transpose fixes every element of the actual enveloping center. -/
theorem rootTranspose_center_fixed (z : Z) :
    unop ((τ).envelopingHom z.val) = z.val := by
  let t := fun a : U => unop ((τ).envelopingHom a)
  have hmul (u v : U) : t (u*v) = t v*t u := by simp only [t,map_mul,unop_mul]
  have hcen : t z.val ∈ Z := by
    rw [Subalgebra.mem_center_iff]
    intro u
    apply (τ).enveloping_involutive.injective
    change t (u*t z.val) = t (t z.val*u)
    rw [hmul,hmul,show t (t z.val) = z.val from (τ).enveloping_involutive _]
    exact (Subalgebra.mem_center_iff.mp z.property (t u)).symm
  have h : (⟨t z.val,hcen⟩ : Z) = z := by
    apply Center.harishChandraHom_injective H Δ
    exact Center.harishChandraProjection_rootTranspose H Δ z.val
  exact congrArg Subtype.val h

variable [CommRing A] [Algebra K A] {M : Type u} [AddCommGroup M]
  [Module K M] [Module A M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K A M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) A M]

local notation "T" => A ⊗[K] U

/-- Any coefficient polynomial in a central element is self-adjoint for the actual contravariant pairing. -/
theorem centralPolynomial_selfAdjoint (b : LinearMap.BilinForm A M)
    (hb : ∀ (u : U) x y, b (u • x) y = b x (unop ((τ).envelopingHom u) • y))
    (z : Z) (p : A[X]) (x y : M) :
    letI := module (K := K) (L := L) (A := A) (M := M)
    b (Jantzen.CoefficientVerma.centralPolynomialAction z p x) y =
      b x (Jantzen.CoefficientVerma.centralPolynomialAction z p y) := by
  letI := module (K := K) (L := L) (A := A) (M := M)
  let f : A[X] →+* Module.End T M := Jantzen.CoefficientVerma.centralPolynomialAction z
  have hC (a : A) (x : M) : f (C a) x = a • x := by
    change (Polynomial.aeval (Jantzen.CoefficientVerma.extendedCentral (A := A) z) (C a)).val • x = _
    rw [Polynomial.aeval_C]
    change algebraMap A T a • x = _
    rw [Algebra.TensorProduct.algebraMap_apply,Algebra.algebraMap_self_apply,tmul_smul,one_smul]
  have hX (x : M) : f X x = z.val • x := by
    change (Polynomial.aeval (Jantzen.CoefficientVerma.extendedCentral (A := A) z) X).val • x = _
    rw [Polynomial.aeval_X]
    change ((1:A) ⊗ₜ[K] z.val) • x = _
    rw [tmul_smul,one_smul]
  have hpow (n : ℕ) (x y : M) : b (f (X^n) x) y = b x (f (X^n) y) := by
    induction n generalizing x y with
    | zero => simp only [pow_zero,map_one,Module.End.one_apply]
    | succ n ih =>
      rw [pow_succ,map_mul,Module.End.mul_apply,Module.End.mul_apply,hX,ih,hb,
        rootTranspose_center_fixed H Δ z]
      have hcomm : Commute (f X) (f (X^n)) := ((Commute.refl X).pow_right n).map f
      rw [← hX]
      exact congrArg (b x) (LinearMap.congr_fun hcomm.eq y)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,LinearMap.add_apply,hp,hq]
  | monomial n a =>
    change b (f (monomial n a) x) y = b x (f (monomial n a) y)
    rw [← C_mul_X_pow_eq_monomial,map_mul,Module.End.mul_apply,Module.End.mul_apply,hC,hC,
      map_smul,LinearMap.smul_apply,map_smul,hpow]

end BGG.CoefficientEnveloping

namespace BGG

/-- Restricting a form with zero left radical to a self-adjoint idempotent image
again gives a form with zero left radical. -/
theorem selfAdjoint_idempotent_range_separates_left {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (b : LinearMap.BilinForm A M)
    (hb : ∀ x, (∀ y, b x y = 0) → x = 0)
    (p : Module.End A M) (hp : IsIdempotentElem p)
    (ha : ∀ x y, b (p x) y = b x (p y)) :
    ∀ x : p.range, (∀ y : p.range, b x.val y.val = 0) → x = 0 := by
  intro x hx
  apply Subtype.ext
  apply hb
  intro y
  have he : p x.val = x.val := by
    obtain ⟨z,hz⟩ := x.property
    rw [← hz]
    exact LinearMap.congr_fun hp.eq z
  calc
    b x.val y = b (p x.val) y := by rw [he]
    _ = b x.val (p y) := ha x.val y
    _ = 0 := hx (p.rangeRestrict y)

end BGG
