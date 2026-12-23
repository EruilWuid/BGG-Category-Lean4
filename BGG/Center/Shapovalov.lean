import BGG.Enveloping.ContravariantForm
import BGG.Center.HarishChandra

/-! Universal Shapovalov pairings and scalar specialization.
Actual transpose-invariance of the Cartan projection and descent to highest-weight
modules are separate results, not hypotheses hidden in the construction below. -/
noncomputable section
namespace BGG.Shapovalov
open MulOpposite
attribute [local instance 100] LieRing.ofAssociativeRing

section General
variable {K L V W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
local notation "U" => UniversalEnvelopingAlgebra K L

/-- Pair two enveloping elements by applying a linear functional to the transpose product. -/
def pairing (τ : LieAntiInvolution K L) (Φ : U →ₗ[K] V) : U →ₗ[K] U →ₗ[K] V where
  toFun u := Φ.comp (LinearMap.mulLeft K (unop (τ.envelopingHom u)))
  map_add' u v := by ext w; simp [add_mul]
  map_smul' c u := by ext v; simp [smul_mul_assoc]

@[simp] theorem pairing_apply (τ : LieAntiInvolution K L) (Φ : U →ₗ[K] V) (u v : U) :
    pairing τ Φ u v = Φ (unop (τ.envelopingHom u) * v) := rfl

/-- Associativity and the anti-homomorphism law give contravariance before specialization. -/
theorem pairing_contravariant (τ : LieAntiInvolution K L) (Φ : U →ₗ[K] V) (a u v : U) :
    pairing τ Φ (a*u) v = pairing τ Φ u (unop (τ.envelopingHom a) * v) := by
  simp only [pairing_apply, map_mul, unop_mul, mul_assoc]

/-- Symmetry follows if the projection is transpose invariant; that input is explicit here. -/
theorem pairing_symmetric (τ : LieAntiInvolution K L) (Φ : U →ₗ[K] V)
    (hΦ : ∀ u, Φ (unop (τ.envelopingHom u)) = Φ u) (u v : U) :
    pairing τ Φ u v = pairing τ Φ v u := by
  have h := hΦ (unop (τ.envelopingHom v) * u)
  simpa only [map_mul, unop_mul, τ.enveloping_involutive v, pairing_apply] using h

@[simp] theorem pairing_one_left (τ : LieAntiInvolution K L) (Φ : U →ₗ[K] V) (v : U) :
    pairing τ Φ 1 v = Φ v := by simp

@[simp] theorem pairing_one_right (τ : LieAntiInvolution K L) (Φ : U →ₗ[K] V) (u : U) :
    pairing τ Φ u 1 = Φ (unop (τ.envelopingHom u)) := by simp

/-- Applying a linear map to values commutes with the universal recipe. -/
theorem pairing_specialize (τ : LieAntiInvolution K L) (Φ : U →ₗ[K] V)
    (f : V →ₗ[K] W) (u v : U) : f (pairing τ Φ u v) = pairing τ (f.comp Φ) u v := rfl

/-- Scalar pairings are contravariant for the actual left regular module. -/
theorem pairing_isContravariant (τ : LieAntiInvolution K L) (Φ : U →ₗ[K] K) :
    IsContravariant τ (pairing τ Φ) := by
  intro a u v
  exact pairing_contravariant τ Φ a u v

/-- A symmetric scalar form is packaged only when transpose invariance has been supplied. -/
def contravariantForm (τ : LieAntiInvolution K L) (Φ : U →ₗ[K] K)
    (hΦ : ∀ u, Φ (unop (τ.envelopingHom u)) = Φ u) : ContravariantForm (M:=U) τ where
  bilin := pairing τ Φ
  symmetric := pairing_symmetric τ Φ hΦ
  contravariant := pairing_isContravariant τ Φ

end General

section Actual
open LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "τ" => Chevalley.rootAntiInvolution H Δ

/-- The actual U(h)-valued pairing built from PBW Cartan projection. -/
def universalPairing : U →ₗ[K] U →ₗ[K] UniversalEnvelopingAlgebra K H :=
  pairing τ (Center.harishChandraProjection H Δ)

@[simp] theorem universalPairing_apply (u v : U) :
    universalPairing H Δ u v =
      Center.harishChandraProjection H Δ (unop ((Chevalley.rootAntiInvolution H Δ).envelopingHom u) * v) := rfl

theorem universalPairing_contravariant (a u v : U) :
    universalPairing H Δ (a*u) v = universalPairing H Δ u (unop ((Chevalley.rootAntiInvolution H Δ).envelopingHom a) * v) :=
  pairing_contravariant τ _ a u v

@[simp] theorem universalPairing_one_one : universalPairing H Δ 1 1 = 1 := by
  simp [universalPairing]

/-- On a Cartan factor the actual universal pairing recovers that factor. -/
@[simp] theorem universalPairing_one_cartan (h : UniversalEnvelopingAlgebra K H) :
    universalPairing H Δ 1 (envelopingMap H.incl h) = h := by
  simp [universalPairing]

/-- Evaluate the actual Cartan-valued pairing at a weight. -/
def scalarPairing (μ : H →ₗ[K] K) : LinearMap.BilinForm K U :=
  pairing τ ((Center.cartanEvaluation H Δ μ).toLinearMap.comp (Center.harishChandraProjection H Δ))

@[simp] theorem scalarPairing_apply (μ : H →ₗ[K] K) (u v : U) :
    scalarPairing H Δ μ u v = Center.cartanEvaluation H Δ μ (universalPairing H Δ u v) := rfl

theorem scalarPairing_isContravariant (μ : H →ₗ[K] K) :
    IsContravariant τ (scalarPairing H Δ μ) := pairing_isContravariant τ _

@[simp] theorem scalarPairing_one_one (μ : H →ₗ[K] K) : scalarPairing H Δ μ 1 1 = 1 := by
  simp

/-- Normalization proves that the actual scalar pairing is nonzero. -/
theorem scalarPairing_nonzero (μ : H →ₗ[K] K) : scalarPairing H Δ μ ≠ 0 := by
  intro hz
  have he := scalarPairing_one_one H Δ μ
  rw [hz] at he
  simp at he

@[simp] theorem scalarPairing_one_cartan (μ : H →ₗ[K] K) (h : UniversalEnvelopingAlgebra K H) :
    scalarPairing H Δ μ 1 (envelopingMap H.incl h) = Center.cartanEvaluation H Δ μ h := by simp

@[simp] theorem scalarPairing_one_iota (μ : H →ₗ[K] K) (h : H) :
    scalarPairing H Δ μ 1 (UniversalEnvelopingAlgebra.ι K (h:L)) = μ h := by
  have he := scalarPairing_one_cartan H Δ μ (UniversalEnvelopingAlgebra.ι K h)
  simpa only [envelopingMap_iota, LieSubalgebra.coe_incl, Center.cartanEvaluation_iota] using he

end Actual
end BGG.Shapovalov

