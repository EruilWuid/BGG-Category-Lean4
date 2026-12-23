import BGG.Jantzen.CoefficientInduction
import BGG.Center.DotOrbit
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Actual one-parameter Borel induction and its coefficient-linear PBW basis. -/
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
namespace BGG.Jantzen.Deformation
open scoped TensorProduct
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L A : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [CommRing A] [Algebra K A] (μ : H →ₗ[K] K) (t : A)

/-- The coefficient-valued Cartan character lambda + t rho. -/
def weight : H →ₗ[K] A :=
  (Algebra.linearMap K A).comp μ + t • (Algebra.linearMap K A).comp (Center.rho H Δ)

@[simp] theorem weight_apply (h : H) :
    weight H Δ μ t h = algebraMap K A (μ h) + t * algebraMap K A (Center.rho H Δ h) := rfl

/-- Projection onto Cartan extends the weight to the actual upper Borel. -/
def borelCharacter : bPos H Δ →ₗ⁅K⁆ A where
  __ := (weight H Δ μ t).comp (BGG.Lie.Triangular.cartanProjection (generatorBasis H Δ))
  map_lie' {x y} := by
    change weight H Δ μ t (BGG.Lie.Triangular.cartanProjection (generatorBasis H Δ) ⁅x,y⁆) = _
    rw [BGG.Lie.Triangular.cartanProjection_eq_zero _
      (BGG.Lie.Triangular.borel_lie_mem_nPos _ x y), map_zero]
    exact (sub_eq_zero.mpr (mul_comm _ _)).symm

/-- The enveloping-algebra character used for actual balanced induction. -/
def character : UniversalEnvelopingAlgebra K (bPos H Δ) →ₐ[K] A :=
  UniversalEnvelopingAlgebra.lift K (borelCharacter H Δ μ t)

/-- Actual induction U(g) tensor over U(b) with the coefficient algebra. -/
abbrev Space := CoefficientInduction.Space (PBW.envelopingMap (bPos H Δ).incl)
  (character H Δ μ t)

/-- Actual PBW factorization, with no assumed normal-form data. -/
def pbwEquiv : Space H Δ μ t ≃ₗ[K] A ⊗[K] UniversalEnvelopingAlgebra K (nNeg H Δ) :=
  CoefficientInduction.pbwEquiv (PBW.envelopingMap (nNeg H Δ).incl)
    (PBW.envelopingMap (bPos H Δ).incl) (Enveloping.negativeBorelPBWEquiv H Δ)
    (Enveloping.negativeBorelPBWEquiv_tmul H Δ) (character H Δ μ t)

instance coefficientAction : Module A (Space H Δ μ t) :=
  CoefficientInduction.coefficientAction (PBW.envelopingMap (nNeg H Δ).incl)
    (PBW.envelopingMap (bPos H Δ).incl) (Enveloping.negativeBorelPBWEquiv H Δ)
    (Enveloping.negativeBorelPBWEquiv_tmul H Δ) (character H Δ μ t)

instance coefficientScalarTower : IsScalarTower K A (Space H Δ μ t) :=
  CoefficientInduction.coefficientScalarTowerSpace (PBW.envelopingMap (nNeg H Δ).incl)
    (PBW.envelopingMap (bPos H Δ).incl) (Enveloping.negativeBorelPBWEquiv H Δ)
    (Enveloping.negativeBorelPBWEquiv_tmul H Δ) (character H Δ μ t)

instance coefficientCommutes : SMulCommClass (UniversalEnvelopingAlgebra K L) A (Space H Δ μ t) :=
  CoefficientInduction.coefficient_commutes (PBW.envelopingMap (nNeg H Δ).incl)
    (PBW.envelopingMap (bPos H Δ).incl) (Enveloping.negativeBorelPBWEquiv H Δ)
    (Enveloping.negativeBorelPBWEquiv_tmul H Δ) (character H Δ μ t)

/-- The actual normal-form identification is linear over A. -/
def pbwEquivA : Space H Δ μ t ≃ₗ[A] A ⊗[K] UniversalEnvelopingAlgebra K (nNeg H Δ) :=
  CoefficientInduction.pbwEquivA (PBW.envelopingMap (nNeg H Δ).incl)
    (PBW.envelopingMap (bPos H Δ).incl) (Enveloping.negativeBorelPBWEquiv H Δ)
    (Enveloping.negativeBorelPBWEquiv_tmul H Δ) (character H Δ μ t)

/-- The PBW basis over the actual coefficient ring. -/
def monomialBasis : Basis (PBW.OrderedWord (finrank K (nNeg H Δ))) A (Space H Δ μ t) :=
  ((PBW.orderedMonomialBasis (negativeRootBasis H Δ)).baseChange A).map (pbwEquivA H Δ μ t).symm

instance free : Module.Free A (Space H Δ μ t) := Module.Free.of_basis (monomialBasis H Δ μ t)

/-- The actual pure-tensor class. -/
def tensor (u : UniversalEnvelopingAlgebra K L) (a : A) : Space H Δ μ t :=
  CoefficientInduction.tensor (PBW.envelopingMap (bPos H Δ).incl) (character H Δ μ t) u a

/-- Highest vector, the class of 1 tensor 1. -/
def generator : Space H Δ μ t := tensor H Δ μ t 1 1

@[simp] theorem pbwEquiv_tensor (c : UniversalEnvelopingAlgebra K (nNeg H Δ)) (a : A) :
    pbwEquiv H Δ μ t (tensor H Δ μ t (PBW.envelopingMap (nNeg H Δ).incl c) a) = a ⊗ₜ[K] c :=
  CoefficientInduction.pbwEquiv_tensor _ _ _ _ _ c a

@[simp] theorem pbwEquiv_generator : pbwEquiv H Δ μ t (generator H Δ μ t) = 1 ⊗ₜ[K] 1 := by
  simpa [generator] using pbwEquiv_tensor H Δ μ t 1 1

/-- Balancing gives the character equation on the highest vector. -/
theorem character_generator (b : UniversalEnvelopingAlgebra K (bPos H Δ)) :
    PBW.envelopingMap (bPos H Δ).incl b • generator H Δ μ t =
      character H Δ μ t b • generator H Δ μ t := by
  rw [generator, tensor, CoefficientInduction.enveloping_smul_tensor]
  rw [show PBW.envelopingMap (bPos H Δ).incl b * 1 = 1 * PBW.envelopingMap (bPos H Δ).incl b by simp]
  rw [CoefficientInduction.tensor_balance]
  exact (CoefficientInduction.smul_tensor (PBW.envelopingMap (nNeg H Δ).incl)
    (PBW.envelopingMap (bPos H Δ).incl) (Enveloping.negativeBorelPBWEquiv H Δ)
    (Enveloping.negativeBorelPBWEquiv_tmul H Δ) (character H Δ μ t) _ 1 1).symm

/-- The Borel Lie character takes its specified value on Cartan. -/
@[simp] theorem borelCharacter_cartan (h : H) :
    borelCharacter H Δ μ t (BGG.Lie.Triangular.cartanToBorel (generatorBasis H Δ) h) =
      weight H Δ μ t h := by
  change weight H Δ μ t (BGG.Lie.Triangular.cartanProjection (generatorBasis H Δ)
    (BGG.Lie.Triangular.cartanToBorel (generatorBasis H Δ) h)) = _
  have he : BGG.Lie.Triangular.cartanToBorel (generatorBasis H Δ) h =
      BGG.Lie.Triangular.borelEquiv (generatorBasis H Δ) (h, 0) := by
    apply Subtype.ext
    simp [BGG.Lie.Triangular.cartanToBorel]
    rfl
  rw [he, BGG.Lie.Triangular.cartanProjection_borelEquiv]

/-- The actual Cartan action on the highest vector. -/
theorem cartan_generator (h : H) :
    UniversalEnvelopingAlgebra.ι K (h : L) • generator H Δ μ t =
      weight H Δ μ t h • generator H Δ μ t := by
  have hh := character_generator H Δ μ t (UniversalEnvelopingAlgebra.ι K
    (BGG.Lie.Triangular.cartanToBorel (generatorBasis H Δ) h))
  simp only [PBW.envelopingMap_iota, character, UniversalEnvelopingAlgebra.lift_ι_apply,
    borelCharacter_cartan] at hh
  exact hh

/-- A PBW vector is exactly the corresponding negative word applied to the highest vector. -/
theorem monomialBasis_apply (w : PBW.OrderedWord (finrank K (nNeg H Δ))) :
    monomialBasis H Δ μ t w = negativeWord H Δ w.val • generator H Δ μ t := by
  apply (pbwEquivA H Δ μ t).injective
  rw [monomialBasis, Basis.map_apply, LinearEquiv.apply_symm_apply, Basis.baseChange_apply]
  change _ = pbwEquiv H Δ μ t _
  rw [generator, tensor, CoefficientInduction.enveloping_smul_tensor, mul_one]
  change _ = pbwEquiv H Δ μ t (tensor H Δ μ t
    (PBW.envelopingMap (nNeg H Δ).incl (PBW.word (negativeRootBasis H Δ) w.val)) 1)
  rw [pbwEquiv_tensor, PBW.orderedMonomialBasis_apply]

/-- Every actual PBW vector is a Cartan eigenvector with the deformed weight. -/
theorem monomialBasis_weight (w : PBW.OrderedWord (finrank K (nNeg H Δ))) (h : H) :
    UniversalEnvelopingAlgebra.ι K (h : L) • monomialBasis H Δ μ t w =
      (weight H Δ μ t h + algebraMap K A (negativeWordWeight H Δ w.val h)) •
        monomialBasis H Δ μ t w := by
  rw [monomialBasis_apply]
  have he : UniversalEnvelopingAlgebra.ι K (h : L) * negativeWord H Δ w.val =
      negativeWordWeight H Δ w.val h • negativeWord H Δ w.val +
        negativeWord H Δ w.val * UniversalEnvelopingAlgebra.ι K (h : L) := by
    have he := lie_negativeWord H Δ h w.val
    rw [Ring.lie_def, sub_eq_iff_eq_add] at he
    exact he
  rw [← mul_smul, he, add_smul, smul_assoc, mul_smul, cartan_generator,
    smul_comm (negativeWord H Δ w.val), add_smul, algebraMap_smul]
  exact add_comm _ _

end BGG.Jantzen.Deformation




