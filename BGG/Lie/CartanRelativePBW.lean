import BGG.Lie.CartanRelativeAugmentation
import BGG.Verma.InductionCharacter

/-! Triangular PBW coordinates with all Cartan factors on the right. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "U₊" => UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "Uʰ" => UniversalEnvelopingAlgebra K H
local notation "T" => U₋ ⊗[K] U₊
local notation "fʰ" => PBW.envelopingMap (LieSubalgebra.incl H)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

/-- Order the actual triangular decomposition with the Cartan as the last factor. -/
def cartanLastEquiv : ((nNeg H Δ × nPos H Δ) × H) ≃ₗ[K] L :=
  let e : ((nNeg H Δ × nPos H Δ) × H) ≃ₗ[K] ((nNeg H Δ × H) × nPos H Δ) :=
    { toFun := fun z => ((z.1.1,z.2),z.1.2)
      invFun := fun z => ((z.1.1,z.2),z.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.trans (triangularEquiv H Δ)

theorem cartanLastEquiv_apply (x : nNeg H Δ) (y : nPos H Δ) (h : H) :
    cartanLastEquiv H Δ ((x,y),h) = x.val+y.val+h.val := by
  change x.val+h.val+y.val = _
  abel

/-- The linear multiplication of two complementary enveloping factors. -/
def rootMultiplication : T →ₗ[K] U :=
  PBW.blockMultiplication (nNeg H Δ).incl (nPos H Δ).incl

/-- Cartan-last PBW coordinates in the actual enveloping algebra. -/
def cartanLastPBW : (T ⊗[K] Uʰ) ≃ₗ[K] U :=
  PBW.tripleDirectSumPBWEquiv (Module.finBasis K (nNeg H Δ)) (Module.finBasis K (nPos H Δ))
    (Module.finBasis K H) (cartanLastEquiv H Δ)

/-- On pure tensors the comparison is multiplication in the prescribed order. -/
theorem cartanLastPBW_tmul (c : T) (b : Uʰ) :
    cartanLastPBW H Δ (c ⊗ₜ[K] b) = rootMultiplication H Δ c * (fʰ) b := by
  induction c using TensorProduct.induction_on with
  | zero =>
    rw [TensorProduct.zero_tmul,map_zero,map_zero,zero_mul]
  | tmul x y =>
    have he := PBW.tripleDirectSumPBWEquiv_tmul
      (Module.finBasis K (nNeg H Δ)) (Module.finBasis K (nPos H Δ))
      (Module.finBasis K H) (nNeg H Δ).incl (nPos H Δ).incl H.incl (cartanLastEquiv H Δ)
      (cartanLastEquiv_apply H Δ) x y b
    change cartanLastPBW H Δ ((x ⊗ₜ[K] y) ⊗ₜ[K] b) = _ at he
    rw [he,rootMultiplication,PBW.blockMultiplication_tmul]
  | add x y hx hy =>
    rw [TensorProduct.add_tmul,map_add,hx,hy,map_add,add_mul]

include Δ in
/-- An ordinary weight defines its actual one-dimensional Cartan Lie character. -/
def cartanCharacter (μ : H →ₗ[K] K) : H →ₗ⁅K⁆ K :=
  { μ with
    map_lie' := by
      intro a b
      letI := (generatorBasis H Δ).isLieAbelian_cartan
      change μ ⁅a,b⁆ = ⁅μ a,μ b⁆
      rw [trivial_lie_zero H H,map_zero]
      change (0:K) = μ a*μ b-μ b*μ a
      rw [mul_comm (μ a) (μ b),sub_self] }

local notation "ε[" μ "]" => CharacterQuotient.character (cartanCharacter H Δ μ)

/-- Evaluate the right Cartan coefficients at the chosen actual Cartan character. -/
def cartanPBWProjection (μ : H →ₗ[K] K) : U →ₗ[K] T :=
  (TensorProduct.rid K T).toLinearMap.comp
    ((TensorProduct.map LinearMap.id (ε[μ]).toLinearMap).comp (cartanLastPBW H Δ).symm.toLinearMap)

/-- Cartan evaluation leaves the root coefficient and evaluates the Cartan factor. -/
theorem cartanPBWProjection_tmul (μ : H →ₗ[K] K) (c : T) (b : Uʰ) :
    cartanPBWProjection H Δ μ (cartanLastPBW H Δ (c ⊗ₜ[K] b)) = (ε[μ]) b • c := by
  simp only [cartanPBWProjection,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul,LinearMap.id_apply,AlgHom.toLinearMap_apply,TensorProduct.rid_tmul]

/-- Right multiplication by a Cartan coefficient becomes its scalar character. -/
theorem cartanPBWProjection_right (μ : H →ₗ[K] K) (u : U) (b : Uʰ) :
    cartanPBWProjection H Δ μ (u * (fʰ) b) = (ε[μ]) b • cartanPBWProjection H Δ μ u := by
  obtain ⟨t,rfl⟩ := (cartanLastPBW H Δ).surjective u
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero,zero_mul,map_zero,smul_zero]
  | tmul c a =>
    have he : cartanLastPBW H Δ (c ⊗ₜ[K] a) * (fʰ) b = cartanLastPBW H Δ (c ⊗ₜ[K] (a*b)) := by
      rw [cartanLastPBW_tmul,cartanLastPBW_tmul,map_mul,mul_assoc]
    rw [he,cartanPBWProjection_tmul,cartanPBWProjection_tmul,map_mul,smul_smul,mul_comm]
  | add x y hx hy => rw [map_add,add_mul,map_add,hx,hy,map_add,smul_add]

end BGG.Lie.CartanQuotient

