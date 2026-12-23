import BGG.Lie.ChevalleyTranspose
import BGG.Center.Shapovalov
import BGG.Center.HarishChandra
import BGG.Enveloping.Anti

/-! Triple PBW extensionality and Cartan projection under transpose. -/
noncomputable section
namespace BGG.Center
open Module TensorProduct LieAlgebra.IsKilling MulOpposite
open BGG.Lie.RootTriangular BGG.Enveloping BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L

/-- Linear maps out of U are determined on the actual three PBW factors. -/
theorem triangular_linearMap_ext [AddCommGroup V] [Module K V] (f g : U →ₗ[K] V)
    (hfg : ∀ (x : UniversalEnvelopingAlgebra K (nNeg H Δ))
      (h : UniversalEnvelopingAlgebra K H) (y : UniversalEnvelopingAlgebra K (nPos H Δ)),
      f (envelopingMap (nNeg H Δ).incl x * envelopingMap H.incl h *
        envelopingMap (nPos H Δ).incl y) =
      g (envelopingMap (nNeg H Δ).incl x * envelopingMap H.incl h *
        envelopingMap (nPos H Δ).incl y)) : f = g := by
  apply LinearMap.ext
  intro u
  obtain ⟨t,rfl⟩ := (triangularPBWEquiv H Δ).surjective u
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul s y =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
    | tmul x h => simpa only [triangularPBWEquiv_tmul] using hfg x h y

/-- The enveloping transpose viewed as a linear endomorphism. -/
def transposeLinearMap (τ : BGG.LieAntiInvolution K L) : U →ₗ[K] U :=
  (opLinearEquiv K).symm.toLinearMap.comp τ.envelopingHom.toLinearMap

@[simp] theorem transposeLinearMap_apply (τ : BGG.LieAntiInvolution K L) (u : U) :
    transposeLinearMap τ u = unop (τ.envelopingHom u) := rfl

/-- Factor-image witnesses suffice to prove invariance of the actual PBW projection. -/
theorem projection_transpose_of_factor_images (τ : BGG.LieAntiInvolution K L)
    (hn : ∀ x : UniversalEnvelopingAlgebra K (nNeg H Δ),
      ∃ y : UniversalEnvelopingAlgebra K (nPos H Δ),
        unop (τ.envelopingHom (envelopingMap (nNeg H Δ).incl x)) =
          envelopingMap (nPos H Δ).incl y ∧ augmentation y = augmentation x)
    (hp : ∀ y : UniversalEnvelopingAlgebra K (nPos H Δ),
      ∃ x : UniversalEnvelopingAlgebra K (nNeg H Δ),
        unop (τ.envelopingHom (envelopingMap (nPos H Δ).incl y)) =
          envelopingMap (nNeg H Δ).incl x ∧ augmentation x = augmentation y)
    (hh : ∀ h : UniversalEnvelopingAlgebra K H,
      unop (τ.envelopingHom (envelopingMap H.incl h)) = envelopingMap H.incl h)
    (u : U) : harishChandraProjection H Δ (unop (τ.envelopingHom u)) =
      harishChandraProjection H Δ u := by
  have he : (harishChandraProjection H Δ).comp (transposeLinearMap τ) =
      harishChandraProjection H Δ := by
    apply triangular_linearMap_ext H Δ
    intro x h y
    obtain ⟨x',hx',hax⟩ := hn x
    obtain ⟨y',hy',hay⟩ := hp y
    change harishChandraProjection H Δ
      (unop (τ.envelopingHom (envelopingMap (nNeg H Δ).incl x *
        envelopingMap H.incl h * envelopingMap (nPos H Δ).incl y))) = _
    simp only [map_mul, unop_mul, hx', hy', hh]
    rw [← mul_assoc, harishChandraProjection_triangular, harishChandraProjection_triangular,
      hax, hay]
    exact smul_comm _ _ _
  exact LinearMap.congr_fun he u

variable [IsAlgClosed K]

/-- The actual Cartan projection is invariant under the proved Chevalley transpose. -/
theorem harishChandraProjection_rootTranspose (u : U) :
    harishChandraProjection H Δ
      (unop ((BGG.Chevalley.rootAntiInvolution H Δ).envelopingHom u)) =
      harishChandraProjection H Δ u :=
  projection_transpose_of_factor_images H Δ (BGG.Chevalley.rootAntiInvolution H Δ)
    (BGG.Chevalley.rootTranspose_negative H Δ) (BGG.Chevalley.rootTranspose_positive H Δ)
    (BGG.Chevalley.rootTranspose_cartan H Δ) u

end BGG.Center

namespace BGG.Shapovalov
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L

/-- Symmetry now holds for the actual universal pairing, with no projection-invariance input. -/
theorem universalPairing_symmetric (u v : U) :
    universalPairing H Δ u v = universalPairing H Δ v u :=
  pairing_symmetric (BGG.Chevalley.rootAntiInvolution H Δ) (BGG.Center.harishChandraProjection H Δ)
    (BGG.Center.harishChandraProjection_rootTranspose H Δ) u v

/-- Every actual scalar specialization is symmetric. -/
theorem scalarPairing_symmetric (μ : H →ₗ[K] K) (u v : U) :
    scalarPairing H Δ μ u v = scalarPairing H Δ μ v u := by
  change BGG.Center.cartanEvaluation H Δ μ (universalPairing H Δ u v) =
    BGG.Center.cartanEvaluation H Δ μ (universalPairing H Δ v u)
  rw [universalPairing_symmetric]

/-- The actual normalized scalar pairing is a symmetric contravariant form on U. -/
def scalarContravariantForm (μ : H →ₗ[K] K) :
    BGG.ContravariantForm (M:=U) (BGG.Chevalley.rootAntiInvolution H Δ) where
  bilin := scalarPairing H Δ μ
  symmetric := scalarPairing_symmetric H Δ μ
  contravariant := scalarPairing_isContravariant H Δ μ

end BGG.Shapovalov


