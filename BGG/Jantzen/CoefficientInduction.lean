import BGG.Verma.TensorInductionPBW
import Mathlib.Algebra.Module.TransferInstance

/-! Induction with a commutative coefficient algebra, with its actual commuting action. -/
noncomputable section
namespace BGG.Jantzen.CoefficientInduction
open scoped TensorProduct
variable {K U B C A : Type*} [CommRing K] [Ring U] [Ring B] [Ring C]
  [CommRing A] [Algebra K U] [Algebra K B] [Algebra K C] [Algebra K A]

/-- The inducing module is the coefficient algebra acted on by the actual character. -/
@[instance_reducible] def coefficientModule (χ : B →ₐ[K] A) : Module B A := Module.compHom A χ.toRingHom

theorem coefficientScalarTower (χ : B →ₐ[K] A) :
    letI := coefficientModule χ
    IsScalarTower K B A := by
  letI := coefficientModule χ
  constructor
  intro k b a
  change χ (k • b) * a = k • (χ b * a)
  rw [map_smul, smul_mul_assoc]

/-- Actual balanced induction from the coefficient-valued character. -/
abbrev Space (f : B →ₐ[K] U) (χ : B →ₐ[K] A) := by
  letI := coefficientModule χ
  exact Induction.Space (V := A) f

variable (e : C →ₐ[K] U) (f : B →ₐ[K] U) (E : C ⊗[K] B ≃ₗ[K] U)
  (hE : ∀ c b, E (c ⊗ₜ[K] b) = e c * f b) (χ : B →ₐ[K] A)

/-- The actual balanced quotient is identified by PBW with the coefficient scalar extension. -/
def pbwEquiv : Space f χ ≃ₗ[K] A ⊗[K] C := by
  letI := coefficientModule χ
  letI := coefficientScalarTower χ
  exact (Induction.pbwEquiv e f E hE).trans (TensorProduct.comm K C A)

/-- Multiplication in the coefficient algebra is a genuine map of inducing modules. -/
def coefficientMul (r : A) :
    letI := coefficientModule χ
    A →ₗ[B] A := by
  letI := coefficientModule χ
  exact
    { toFun := fun a => r * a
      map_add' := fun a b => mul_add r a b
      map_smul' := fun b a => by change r * (χ b * a) = χ b * (r * a); ring }

/-- Inducing coefficient multiplication gives an actual U-linear endomorphism. -/
def coefficientMap (r : A) : Space f χ →ₗ[U] Space f χ := by
  letI := coefficientModule χ
  letI := coefficientScalarTower χ
  exact Induction.map f (coefficientMul χ r)

/-- PBW intertwines the induced coefficient maps with the ordinary scalar action. -/
theorem pbwEquiv_coefficientMap (r : A) (x : Space f χ) :
    pbwEquiv e f E hE χ (coefficientMap f χ r x) = r • pbwEquiv e f E hE χ x := by
  letI := coefficientModule χ
  letI := coefficientScalarTower χ
  change (TensorProduct.comm K C A) (Induction.toPBW e f E hE
    (Induction.map f (coefficientMul χ r) x)) =
      r • (TensorProduct.comm K C A) (Induction.toPBW e f E hE x)
  rw [Induction.toPBW_map]
  generalize Induction.toPBW e f E hE x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
      change (r * a) ⊗ₜ[K] c = r • (a ⊗ₜ[K] c)
      rw [TensorProduct.smul_tmul']
      rfl
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- The coefficient module structure transferred through the proved PBW isomorphism. -/
@[instance_reducible] def coefficientAction : Module A (Space f χ) :=
  (pbwEquiv e f E hE χ).toAddEquiv.module A

/-- PBW is an isomorphism over the coefficient algebra, not only over K. -/
def pbwEquivA :
    letI := coefficientAction e f E hE χ
    Space f χ ≃ₗ[A] A ⊗[K] C :=
  (pbwEquiv e f E hE χ).toAddEquiv.linearEquiv A

/-- The transferred scalar action equals actual induction of coefficient multiplication. -/
theorem coefficient_smul (r : A) (x : Space f χ) :
    letI := coefficientAction e f E hE χ
    r • x = coefficientMap f χ r x := by
  letI := coefficientAction e f E hE χ
  apply (pbwEquiv e f E hE χ).injective
  change pbwEquivA e f E hE χ (r • x) = _
  rw [map_smul]
  exact (pbwEquiv_coefficientMap e f E hE χ r x).symm

/-- The original K action agrees with restriction of the coefficient action. -/
theorem coefficientScalarTowerSpace :
    letI := coefficientAction e f E hE χ
    IsScalarTower K A (Space f χ) :=
  (pbwEquiv e f E hE χ).isScalarTower A

/-- Coefficient multiplication commutes with the actual enveloping-algebra action. -/
theorem coefficient_commutes :
    letI := coefficientAction e f E hE χ
    SMulCommClass U A (Space f χ) := by
  letI := coefficientAction e f E hE χ
  constructor
  intro u r x
  rw [coefficient_smul, coefficient_smul]
  exact ((coefficientMap f χ r).map_smul u x).symm

/-- The class of a pure tensor in the actual balanced quotient. -/
def tensor (u : U) (a : A) : Space f χ := by
  letI := coefficientModule χ
  exact Induction.tensor f u a

/-- The actual PBW normal form of a negative pure tensor. -/
@[simp] theorem pbwEquiv_tensor (c : C) (a : A) :
    pbwEquiv e f E hE χ (tensor f χ (e c) a) = a ⊗ₜ[K] c := by
  letI := coefficientModule χ
  letI := coefficientScalarTower χ
  change (TensorProduct.comm K C A) (Induction.toPBW e f E hE
    (Induction.fromPBW e f (c ⊗ₜ[K] a))) = _
  rw [Induction.toPBW_fromPBW]
  rfl

/-- Coefficient multiplication acts on the coefficient of every pure tensor. -/
theorem smul_tensor (r : A) (u : U) (a : A) :
    letI := coefficientAction e f E hE χ
    r • tensor f χ u a = tensor f χ u (r * a) := by
  letI := coefficientAction e f E hE χ
  rw [coefficient_smul]
  rfl

/-- The defining balancing relation is retained by the coefficient model. -/
theorem tensor_balance (u : U) (b : B) (a : A) :
    tensor f χ (u * f b) a = tensor f χ u (χ b * a) := by
  letI := coefficientModule χ
  letI := coefficientScalarTower χ
  exact Induction.tensor_balance f u b a

/-- Left multiplication is the genuine enveloping-algebra action. -/
theorem enveloping_smul_tensor (v u : U) (a : A) :
    v • tensor f χ u a = tensor f χ (v * u) a := by
  letI := coefficientModule χ
  letI := coefficientScalarTower χ
  exact Induction.smul_tensor f v u a
end BGG.Jantzen.CoefficientInduction


