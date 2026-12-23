import BGG.Jantzen.BalancedForm
import BGG.Jantzen.LocalReduction
import BGG.Verma.ShapovalovMatrix

/-! The actual coefficient-valued Shapovalov form on the deformed induced module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling MulOpposite BGG.Lie.RootTriangular
variable {K L A : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [CommRing A] [Algebra K A] (μ : H →ₗ[K] K) (t : A)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "τ" => Chevalley.rootAntiInvolution H Δ

/-- The coefficient-valued Cartan weight is a Lie character. -/
def cartanLieCharacter : H →ₗ⁅K⁆ A where
  __ := weight H Δ μ t
  map_lie' {x y} := by
    letI := (generatorBasis H Δ).isLieAbelian_cartan
    change weight H Δ μ t ⁅x,y⁆ = ⁅weight H Δ μ t x, weight H Δ μ t y⁆
    rw [trivial_lie_zero H H, map_zero]
    exact (sub_eq_zero.mpr (mul_comm _ _)).symm

/-- Actual evaluation of the Cartan enveloping algebra at mu+t rho. -/
def cartanEvaluation : UniversalEnvelopingAlgebra K H →ₐ[K] A :=
  UniversalEnvelopingAlgebra.lift K (cartanLieCharacter H Δ μ t)

@[simp] theorem cartanEvaluation_iota (h : H) :
    cartanEvaluation H Δ μ t (UniversalEnvelopingAlgebra.ι K h) = weight H Δ μ t h :=
  UniversalEnvelopingAlgebra.lift_ι_apply K _ h

/-- The Borel character factors through the actual Cartan enveloping projection. -/
theorem cartanEvaluation_borel :
    (cartanEvaluation H Δ μ t).comp (Center.borelCartanEnveloping H Δ) = character H Δ μ t := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext x
  simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
    Center.borelCartanEnveloping, PBW.envelopingMap_iota, cartanEvaluation_iota,
    character, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- Evaluate the actual PBW Cartan projection. -/
def formFunctional : U →ₗ[K] A :=
  (cartanEvaluation H Δ μ t).toLinearMap.comp (Center.harishChandraProjection H Δ)

/-- The coefficient-valued pairing before taking the actual induced quotient. -/
def rawPairing : U →ₗ[K] U →ₗ[K] A := Shapovalov.pairing τ (formFunctional H Δ μ t)

@[simp] theorem rawPairing_apply (u v : U) :
    rawPairing H Δ μ t u v = cartanEvaluation H Δ μ t (Shapovalov.universalPairing H Δ u v) := rfl

theorem rawPairing_symmetric (u v : U) : rawPairing H Δ μ t u v = rawPairing H Δ μ t v u := by
  simp only [rawPairing_apply, Shapovalov.universalPairing_symmetric H Δ u v]

/-- The full U(b) balancing relation is proved by the actual PBW projection. -/
theorem rawPairing_balance (u v : U) (b : UniversalEnvelopingAlgebra K (bPos H Δ)) :
    rawPairing H Δ μ t u (v * PBW.envelopingMap (bPos H Δ).incl b) =
      character H Δ μ t b * rawPairing H Δ μ t u v := by
  change cartanEvaluation H Δ μ t (Center.harishChandraProjection H Δ
    (unop ((Chevalley.rootAntiInvolution H Δ).envelopingHom u) * (v * PBW.envelopingMap (bPos H Δ).incl b))) = _
  rw [← mul_assoc]
  have he := Center.PBWProjection.projection_right (PBW.envelopingMap (nNeg H Δ).incl)
    (PBW.envelopingMap (bPos H Δ).incl) Center.augmentation (Center.borelCartanEnveloping H Δ)
    (Enveloping.negativeBorelPBWEquiv H Δ) (Enveloping.negativeBorelPBWEquiv_tmul H Δ)
    (unop ((Chevalley.rootAntiInvolution H Δ).envelopingHom u) * v) b
  change Center.harishChandraProjection H Δ _ =
    Center.harishChandraProjection H Δ _ * Center.borelCartanEnveloping H Δ b at he
  rw [he, map_mul]
  have hb := DFunLike.congr_fun (cartanEvaluation_borel H Δ μ t) b
  change cartanEvaluation H Δ μ t (Center.borelCartanEnveloping H Δ b) = character H Δ μ t b at hb
  rw [hb]
  exact mul_comm _ _

/-- The actual R-valued bilinear form is obtained by two proved balanced descents. -/
def form : LinearMap.BilinForm A (Space H Δ μ t) :=
  CoefficientInduction.pairingA (PBW.envelopingMap (bPos H Δ).incl) (character H Δ μ t)
    (rawPairing H Δ μ t) (rawPairing_balance H Δ μ t) (rawPairing_symmetric H Δ μ t)
    (PBW.envelopingMap (nNeg H Δ).incl) (Enveloping.negativeBorelPBWEquiv H Δ)
    (Enveloping.negativeBorelPBWEquiv_tmul H Δ)

@[simp] theorem form_tensor (u v : U) (a c : A) :
    form H Δ μ t (tensor H Δ μ t u a) (tensor H Δ μ t v c) =
      a * (cartanEvaluation H Δ μ t (Shapovalov.universalPairing H Δ u v) * c) := rfl

/-- Actual symmetry of the descended form. -/
theorem form_symmetric (x y : Space H Δ μ t) : form H Δ μ t x y = form H Δ μ t y x :=
  CoefficientInduction.pairingK_symmetric _ _ _ _ _ x y

/-- The highest vector has norm one. -/
@[simp] theorem form_generator : form H Δ μ t (generator H Δ μ t) (generator H Δ μ t) = 1 := by
  rw [generator, form_tensor, Shapovalov.universalPairing_one_one, map_one, mul_one, one_mul]

/-- Contravariance for the actual U(g) action and the actual Chevalley transpose. -/
theorem form_contravariant (a : U) (x y : Space H Δ μ t) :
    form H Δ μ t (a • x) y = form H Δ μ t x (unop ((Chevalley.rootAntiInvolution H Δ).envelopingHom a) • y) :=
  CoefficientInduction.pairingK_contravariant _ _ _ _ _
    (fun a => unop ((Chevalley.rootAntiInvolution H Δ).envelopingHom a))
    (Shapovalov.pairing_contravariant τ (formFunctional H Δ μ t)) a x y

/-- The actual PBW Gram entries are evaluated universal Shapovalov entries. -/
theorem form_monomial (i j : PBW.OrderedWord (finrank K (nNeg H Δ))) :
    form H Δ μ t (monomialBasis H Δ μ t i) (monomialBasis H Δ μ t j) =
      cartanEvaluation H Δ μ t
        (Shapovalov.universalPairing H Δ (negativeWord H Δ i.val) (negativeWord H Δ j.val)) := by
  rw [monomialBasis_apply, monomialBasis_apply, generator, tensor,
    CoefficientInduction.enveloping_smul_tensor, CoefficientInduction.enveloping_smul_tensor,
    mul_one, mul_one]
  change form H Δ μ t (tensor H Δ μ t _ 1) (tensor H Δ μ t _ 1) = _
  rw [form_tensor, mul_one, one_mul]

/-- The finite weight-fiber basis is the corresponding subset of actual PBW vectors. -/
@[simp] theorem weightBasis_coe (ν : H →ₗ[K] K) (w : WeightWords H Δ ν) :
    ((weightBasis H Δ μ t ν w : weightSpace H Δ μ t ν) : Space H Δ μ t) =
      monomialBasis H Δ μ t w.val := by
  simp only [weightBasis, Basis.map_apply, Basis.span_apply]
  rfl

/-- The form restricted to the actual finite free Cartan weight lattice. -/
def weightForm (ν : H →ₗ[K] K) : LinearMap.BilinForm A (weightSpace H Δ μ t ν) :=
  (form H Δ μ t).restrict (weightSpace H Δ μ t ν)

/-- Its Gram matrix uses the proved actual weight-lattice basis. -/
def weightMatrix (ν : H →ₗ[K] K) : Matrix (WeightWords H Δ ν) (WeightWords H Δ ν) A :=
  LinearMap.BilinForm.toMatrix (weightBasis H Δ μ t ν) (weightForm H Δ μ t ν)

/-- Actual matrix equality with the universal matrix evaluated along mu+t rho. -/
theorem weightMatrix_eq (ν : H →ₗ[K] K) :
    weightMatrix H Δ μ t ν = (Verma.shapovalovMatrix H Δ ν).map (cartanEvaluation H Δ μ t) := by
  ext i j
  simp only [weightMatrix, LinearMap.BilinForm.toMatrix_apply, Matrix.map_apply]
  change form H Δ μ t (weightBasis H Δ μ t ν i) (weightBasis H Δ μ t ν j) = _
  rw [weightBasis_coe, weightBasis_coe, form_monomial]
  rfl

end BGG.Jantzen.Deformation
