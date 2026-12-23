import BGG.Jantzen.CoefficientSpecialization
import BGG.Center.VermaCharacterCore
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Actual Verma induction for a Cartan character valued in an arbitrary coefficient algebra. -/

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
local notation "Uᵇ" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "i₋" => PBW.envelopingMap (LieSubalgebra.incl (nNeg H Δ))
local notation "iᵇ" => PBW.envelopingMap (LieSubalgebra.incl (bPos H Δ))
local notation "P" => negativeBorelPBWEquiv H Δ
local notation "P_apply" => negativeBorelPBWEquiv_tmul H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

/-- Extend a coefficient-valued Cartan character trivially across the positive nilradical. -/
def borelLieCharacter : bPos H Δ →ₗ⁅K⁆ A where
  __ := ξ.comp (BGG.Lie.Triangular.cartanProjection (generatorBasis H Δ))
  map_lie' {x y} := by
    change ξ (BGG.Lie.Triangular.cartanProjection (generatorBasis H Δ) ⁅x,y⁆) = _
    rw [BGG.Lie.Triangular.cartanProjection_eq_zero _
      (BGG.Lie.Triangular.borel_lie_mem_nPos _ x y),map_zero]
    exact (sub_eq_zero.mpr (mul_comm _ _)).symm

def character : Uᵇ →ₐ[K] A := UniversalEnvelopingAlgebra.lift K (borelLieCharacter H Δ ξ)

/-- The induced module uses the actual enveloping algebra and the coefficient character. -/
abbrev Space := CoefficientInduction.Space (iᵇ) (character H Δ ξ)

instance coefficientAction : Module A (Space H Δ ξ) :=
  CoefficientInduction.coefficientAction (i₋) (iᵇ) (P) (P_apply) (character H Δ ξ)

instance coefficientTower : IsScalarTower K A (Space H Δ ξ) :=
  CoefficientInduction.coefficientScalarTowerSpace (i₋) (iᵇ) (P) (P_apply) (character H Δ ξ)

instance commutingActions : SMulCommClass U A (Space H Δ ξ) :=
  CoefficientInduction.coefficient_commutes (i₋) (iᵇ) (P) (P_apply) (character H Δ ξ)

/-- The actual PBW factorization is linear over the coefficient algebra. -/
def pbwEquiv : Space H Δ ξ ≃ₗ[A] A ⊗[K] U⁻ :=
  CoefficientInduction.pbwEquivA (i₋) (iᵇ) (P) (P_apply) (character H Δ ξ)

def tensor (u : U) (a : A) : Space H Δ ξ := CoefficientInduction.tensor (iᵇ) (character H Δ ξ) u a

def generator : Space H Δ ξ := tensor H Δ ξ 1 1

theorem pbwEquiv_tensor (x : U⁻) (a : A) : pbwEquiv H Δ ξ (tensor H Δ ξ ((i₋) x) a) = a ⊗ₜ[K] x :=
  CoefficientInduction.pbwEquiv_tensor (i₋) (iᵇ) (P) (P_apply) (character H Δ ξ) x a

/-- The PBW basis is obtained by extending scalars on the negative enveloping basis. -/
def monomialBasis : Basis (PBW.OrderedWord (finrank K (nNeg H Δ))) A (Space H Δ ξ) :=
  ((PBW.orderedMonomialBasis (negativeRootBasis H Δ)).baseChange A).map (pbwEquiv H Δ ξ).symm

instance free : Module.Free A (Space H Δ ξ) := Module.Free.of_basis (monomialBasis H Δ ξ)

theorem monomialBasis_apply (w : PBW.OrderedWord (finrank K (nNeg H Δ))) :
    monomialBasis H Δ ξ w = negativeWord H Δ w.val • generator H Δ ξ := by
  apply (pbwEquiv H Δ ξ).injective
  rw [monomialBasis,Basis.map_apply,LinearEquiv.apply_symm_apply,Basis.baseChange_apply]
  change _ = pbwEquiv H Δ ξ (negativeWord H Δ w.val • CoefficientInduction.tensor _ _ 1 1)
  rw [CoefficientInduction.enveloping_smul_tensor,mul_one]
  change _ = pbwEquiv H Δ ξ (tensor H Δ ξ
    ((i₋) (PBW.word (negativeRootBasis H Δ) w.val)) 1)
  rw [pbwEquiv_tensor,PBW.orderedMonomialBasis_apply]

theorem character_generator (b : Uᵇ) : (iᵇ) b • generator H Δ ξ = character H Δ ξ b • generator H Δ ξ := by
  rw [generator,tensor,CoefficientInduction.enveloping_smul_tensor]
  rw [show (iᵇ) b * 1 = 1 * (iᵇ) b by simp,CoefficientInduction.tensor_balance]
  exact (CoefficientInduction.smul_tensor (i₋) (iᵇ) (P) (P_apply) (character H Δ ξ) _ 1 1).symm

theorem cartan_generator (h : H) : UniversalEnvelopingAlgebra.ι K (h:L) • generator H Δ ξ =
    ξ h • generator H Δ ξ := by
  let h' := BGG.Lie.Triangular.cartanToBorel (generatorBasis H Δ) h
  have he : borelLieCharacter H Δ ξ h' = ξ h := by
    change ξ (BGG.Lie.Triangular.cartanProjection (generatorBasis H Δ) h') = ξ h
    have hf : h' = BGG.Lie.Triangular.borelEquiv (generatorBasis H Δ) (h,0) := by
      apply Subtype.ext
      simp [h',BGG.Lie.Triangular.cartanToBorel]
    rw [hf,BGG.Lie.Triangular.cartanProjection_borelEquiv]
  have hh := character_generator H Δ ξ (UniversalEnvelopingAlgebra.ι K h')
  simp only [PBW.envelopingMap_iota,character,UniversalEnvelopingAlgebra.lift_ι_apply,he] at hh
  exact hh

/-- Every PBW vector is an eigenvector of the actual Cartan action over the coefficient algebra. -/
theorem monomialBasis_weight (w : PBW.OrderedWord (finrank K (nNeg H Δ))) (h : H) :
    UniversalEnvelopingAlgebra.ι K (h:L) • monomialBasis H Δ ξ w =
      (ξ h + algebraMap K A (negativeWordWeight H Δ w.val h)) • monomialBasis H Δ ξ w := by
  rw [monomialBasis_apply]
  have he : UniversalEnvelopingAlgebra.ι K (h:L) * negativeWord H Δ w.val =
      negativeWordWeight H Δ w.val h • negativeWord H Δ w.val +
        negativeWord H Δ w.val * UniversalEnvelopingAlgebra.ι K (h:L) := by
    have h := lie_negativeWord H Δ h w.val
    rw [Ring.lie_def,sub_eq_iff_eq_add] at h
    exact h
  rw [← mul_smul,he,add_smul,smul_assoc,mul_smul,cartan_generator,smul_comm (negativeWord H Δ w.val),
    add_smul,algebraMap_smul]
  exact add_comm _ _

variable {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B)

theorem map_character : f.comp (character H Δ ξ) = character H Δ (f.toLinearMap.comp ξ) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext b
  simp only [LieHom.comp_apply,AlgHom.toLieHom_apply,AlgHom.comp_apply,character,UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- Specialize the coefficient algebra and the highest-weight values together. -/
def specialize : Space H Δ ξ →ₗ[U] Space H Δ (f.toLinearMap.comp ξ) :=
  CoefficientInduction.specialize (iᵇ) _ _ f (map_character H Δ ξ f)

theorem specialize_generator : specialize H Δ ξ f (generator H Δ ξ) = generator H Δ (f.toLinearMap.comp ξ) := by
  change CoefficientInduction.specialize (iᵇ) _ _ f (map_character H Δ ξ f)
    (CoefficientInduction.tensor (iᵇ) _ 1 1) = _
  rw [CoefficientInduction.specialize_tensor,map_one]
  rfl

end BGG.Jantzen.CoefficientVerma
