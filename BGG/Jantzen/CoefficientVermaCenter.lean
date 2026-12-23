import BGG.Jantzen.CoefficientVermaHighest

/-! The actual Harish-Chandra scalar on arbitrary coefficient-valued Verma modules. -/

noncomputable section

namespace BGG.Jantzen.CoefficientVerma

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Enveloping
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L A : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) [CommRing A] [Algebra K A] (ξ : H →ₗ[K] A)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "U⁻" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "E" => Space H Δ ξ
local notation "g" => generator H Δ ξ
local notation "P" => negativeBorelPBWEquiv H Δ
local notation "i₋" => PBW.envelopingMap (LieSubalgebra.incl (nNeg H Δ))
local notation "iᵇ" => PBW.envelopingMap (LieSubalgebra.incl (bPos H Δ))
local notation "ε" => (Center.augmentation : U⁻ →ₐ[K] K)
local notation "HC" => Center.harishChandraProjection H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

/-- The Cartan Lie character into a commutative coefficient algebra. -/
def cartanLieCharacter : H →ₗ⁅K⁆ A where
  __ := ξ
  map_lie' {x y} := by
    let := (generatorBasis H Δ).isLieAbelian_cartan
    change ξ ⁅x,y⁆ = ⁅ξ x,ξ y⁆
    rw [trivial_lie_zero H H,map_zero]
    simp [Ring.lie_def,mul_comm]

/-- Evaluate the actual Cartan enveloping algebra in the coefficient ring. -/
def cartanEvaluation : UniversalEnvelopingAlgebra K H →ₐ[K] A :=
  UniversalEnvelopingAlgebra.lift K (cartanLieCharacter H Δ ξ)

theorem cartanEvaluation_borel (y : UniversalEnvelopingAlgebra K (bPos H Δ)) :
    cartanEvaluation H Δ ξ (Center.borelCartanEnveloping H Δ y) = character H Δ ξ y := by
  have h : (cartanEvaluation H Δ ξ).comp (Center.borelCartanEnveloping H Δ) = character H Δ ξ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    simp only [LieHom.comp_apply,AlgHom.toLieHom_apply,AlgHom.comp_apply,cartanEvaluation,
      Center.borelCartanEnveloping,character,PBW.envelopingMap_iota,UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  exact AlgHom.congr_fun h y

/-- Extract the constant negative PBW coefficient with actual coefficient-ring linearity. -/
def highestCoefficient : E →ₗ[A] A :=
  (TensorProduct.AlgebraTensorModule.rid K A A).toLinearMap.comp
    ((TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A) (ε).toLinearMap).comp
      (pbwEquiv H Δ ξ).toLinearMap)

theorem highestCoefficient_negative (x : U⁻) : highestCoefficient H Δ ξ ((i₋) x • g) = algebraMap K A ((ε) x) := by
  change TensorProduct.AlgebraTensorModule.rid K A A
    (TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A) (ε).toLinearMap
      (pbwEquiv H Δ ξ ((i₋) x • CoefficientInduction.tensor (iᵇ) _ 1 1))) = _
  rw [CoefficientInduction.enveloping_smul_tensor,mul_one]
  change _ = algebraMap K A ((ε) x)
  rw [show CoefficientInduction.tensor (iᵇ) (character H Δ ξ) ((i₋) x) 1 =
      tensor H Δ ξ ((i₋) x) 1 from rfl,pbwEquiv_tensor,
    TensorProduct.AlgebraTensorModule.map_tmul,LinearMap.id_apply,AlgHom.toLinearMap_apply,
    TensorProduct.AlgebraTensorModule.rid_tmul,Algebra.smul_def,mul_one]

theorem highestCoefficient_generator : highestCoefficient H Δ ξ g = 1 := by
  simpa only [map_one,one_smul] using highestCoefficient_negative H Δ ξ (1:U⁻)

/-- The highest coefficient of a cyclic action is the true Harish-Chandra projection evaluation. -/
theorem highestCoefficient_smul_generator (a : U) :
    highestCoefficient H Δ ξ (a • g) = cartanEvaluation H Δ ξ (HC a) := by
  obtain ⟨z,rfl⟩ := (P).surjective a
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [negativeBorelPBWEquiv_tmul,mul_smul,character_generator,smul_comm,map_smul,
      highestCoefficient_negative,Center.harishChandraProjection_factor,map_smul,cartanEvaluation_borel]
    change character H Δ ξ y * algebraMap K A ((ε) x) = (ε) x • character H Δ ξ y
    rw [Algebra.smul_def,mul_comm]
  | add v w hv hw => simp only [map_add,add_smul,hv,hw]

/-- A central element acts on the highest line by its actual coefficient-valued HC character. -/
theorem central_smul_generator (z : Subalgebra.center K U) : z.val • g =
    cartanEvaluation H Δ ξ (HC z.val) • g := by
  have hcomm (h : H) : UniversalEnvelopingAlgebra.ι K (h:L) • (z.val • g) = ξ h • (z.val • g) := by
    rw [← mul_smul,Subalgebra.mem_center_iff.mp z.property,mul_smul,cartan_generator,smul_comm]
  have he := highestWeight_eq_smul_generator H Δ ξ (z.val • g) hcomm
  have hc := congrArg (highestCoefficient H Δ ξ) he
  rw [highestCoefficient_smul_generator,map_smul,highestCoefficient_generator,smul_eq_mul,mul_one] at hc
  exact he.trans (congrArg (fun a : A => a • g) hc.symm)

/-- Central action on every vector of the coefficient-valued Verma module, over any coefficient algebra. -/
theorem central_smul (z : Subalgebra.center K U) (v : E) : z.val • v = cartanEvaluation H Δ ξ (HC z.val) • v := by
  let f : E →ₗ[A] E := { toFun := fun x => z.val • x, map_add' := smul_add _, map_smul' := smul_comm _ }
  let q : E →ₗ[A] E := cartanEvaluation H Δ ξ (HC z.val) • LinearMap.id
  have h : f=q := by
    apply (monomialBasis H Δ ξ).ext
    intro w
    change z.val • monomialBasis H Δ ξ w = cartanEvaluation H Δ ξ (HC z.val) • monomialBasis H Δ ξ w
    rw [monomialBasis_apply,← mul_smul,← Subalgebra.mem_center_iff.mp z.property,mul_smul,
      central_smul_generator,smul_comm]
  exact LinearMap.congr_fun h v

end BGG.Jantzen.CoefficientVerma
