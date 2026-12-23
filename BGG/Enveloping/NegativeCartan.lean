import BGG.Enveloping.Triangular
import BGG.Enveloping.PBW.Weights
import BGG.Center.HarishChandra

/-! The actual Cartan derivations on the negative enveloping algebra, diagonal in PBW coordinates. -/

noncomputable section

namespace BGG.Enveloping.NegativeCartan

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "V" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "B" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "j" => PBW.envelopingMap (LieSubalgebra.incl (nNeg H Δ))

/-- The negative enveloping algebra injects by PBW triangular multiplication. -/
theorem inclusion_injective : Function.Injective (j : V →ₐ[K] U) := by
  let r : (V ⊗[K] B) →ₗ[K] V :=
    (TensorProduct.rid K V).toLinearMap.comp
      (TensorProduct.map LinearMap.id (Center.augmentation : B →ₐ[K] K).toLinearMap)
  have hr (x : V) : r (x ⊗ₜ[K] (1 : B)) = x := by
    simp [r]
  intro x y h
  apply (Function.LeftInverse.injective (f := fun v : V => v ⊗ₜ[K] (1 : B)) hr)
  apply (negativeBorelPBWEquiv H Δ).injective
  simpa only [negativeBorelPBWEquiv_tmul, map_one, mul_one] using h

/-- The PBW basis chosen from the negative root eigenbasis. -/
def rootPBWBasis : Basis (OrderedWord (finrank K (nNeg H Δ))) K V :=
  orderedMonomialBasis (negativeRootBasis H Δ)

/-- The Cartan operator acts on each PBW monomial by its root weight. -/
def operator (h : H) : Module.End K V :=
  (rootPBWBasis H Δ).constr K
    (fun w => negativeWordWeight H Δ w.val h • rootPBWBasis H Δ w)

@[simp] theorem operator_basis (h : H) (w : OrderedWord (finrank K (nNeg H Δ))) :
    operator H Δ h (rootPBWBasis H Δ w) = negativeWordWeight H Δ w.val h • rootPBWBasis H Δ w :=
  (rootPBWBasis H Δ).constr_basis K _ w

/-- The PBW operator agrees with the ambient Cartan commutator after inclusion. -/
theorem inclusion_operator (h : H) (u : V) :
    (j : V →ₐ[K] U) (operator H Δ h u) = ⁅UniversalEnvelopingAlgebra.ι K (h : L), (j : V →ₐ[K] U) u⁆ := by
  let t := UniversalEnvelopingAlgebra.ι K (h : L)
  let a : Module.End K U := (LinearMap.mul K U) t - (LinearMap.mul K U).flip t
  have he : (j : V →ₐ[K] U).toLinearMap.comp (operator H Δ h) =
      a.comp (j : V →ₐ[K] U).toLinearMap := by
    apply (rootPBWBasis H Δ).ext
    intro w
    change (j : V →ₐ[K] U) (operator H Δ h (rootPBWBasis H Δ w)) =
      ⁅UniversalEnvelopingAlgebra.ι K (h : L), (j : V →ₐ[K] U) (rootPBWBasis H Δ w)⁆
    rw [operator_basis, map_smul]
    simpa only [rootPBWBasis, orderedMonomialBasis_apply, negativeWord] using
      (lie_negativeWord H Δ h w.val).symm
  exact LinearMap.congr_fun he u

/-- The Cartan operator is a derivation on the negative enveloping algebra. -/
theorem operator_mul (h : H) (x y : V) :
    operator H Δ h (x * y) = operator H Δ h x * y + x * operator H Δ h y := by
  apply inclusion_injective H Δ
  simp only [map_mul, map_add, inclusion_operator, Ring.lie_def, sub_mul, mul_sub, mul_assoc]
  abel

@[simp] theorem operator_one (h : H) : operator H Δ h (1 : V) = 0 := by
  apply inclusion_injective H Δ
  simp [inclusion_operator, Ring.lie_def]

/-- The commuting Cartan operators form a representation on the negative enveloping algebra. -/
def representation : H →ₗ⁅K⁆ Module.End K V where
  toFun := operator H Δ
  map_add' h k := by
    apply (rootPBWBasis H Δ).ext
    intro w
    simp only [operator_basis, map_add, LinearMap.add_apply, add_smul]
  map_smul' c h := by
    apply (rootPBWBasis H Δ).ext
    intro w
    simp only [operator_basis, map_smul, LinearMap.smul_apply, smul_smul, smul_eq_mul,
      RingHom.id_apply]
  map_lie' {h k} := by
    letI := (generatorBasis H Δ).isLieAbelian_cartan
    rw [trivial_lie_zero H H, Ring.lie_def]
    apply (rootPBWBasis H Δ).ext
    intro w
    simp only [operator_basis, map_zero, zero_smul, LinearMap.sub_apply,
      Module.End.mul_apply, map_smul, smul_smul, mul_comm, sub_self]

end BGG.Enveloping.NegativeCartan
