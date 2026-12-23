import BGG.Enveloping.Anti
import BGG.CategoryO.Predicates

/-! Transpose action from a specified Lie anti-involution. No existence of that
anti-involution, or preservation of category O, is assumed as an axiom. -/
noncomputable section
namespace BGG
attribute [local instance 100] LieRing.ofAssociativeRing
namespace LieAntiInvolution
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- The negative of a Lie anti-involution is a Lie homomorphism. -/
def negLieHom (τ : LieAntiInvolution K L) : L →ₗ⁅K⁆ L where
  toLinearMap := -τ.toLinearMap
  map_lie' {x y} := by
    change -τ.toLinearMap ⁅x,y⁆ = ⁅-τ.toLinearMap x,-τ.toLinearMap y⁆
    rw [τ.map_lie, neg_lie, lie_neg, neg_neg, ← lie_skew, neg_neg]

/-- Full dual with action `(x • φ)(m) = φ(τ(x) • m)`. Use locally to avoid
confusing this with the usual contragredient action. -/
def dualLieRingModule (τ : LieAntiInvolution K L) : LieRingModule L (Module.Dual K M) :=
  LieRingModule.compLieHom (Module.Dual K M) τ.negLieHom

theorem dualLieModule (τ : LieAntiInvolution K L) :
    letI := τ.dualLieRingModule (M := M)
    LieModule K L (Module.Dual K M) :=
  LieModule.compLieHom (Module.Dual K M) τ.negLieHom

@[simp] theorem dual_lie_apply (τ : LieAntiInvolution K L) (x : L)
    (φ : Module.Dual K M) (m : M) :
    letI := τ.dualLieRingModule (M := M)
    ⁅x,φ⁆ m = φ ⁅τ.toLinearMap x,m⁆ := by
  change -φ ⁅-τ.toLinearMap x,m⁆ = _
  simp

/-- The compatible enveloping action on the full transpose dual. -/
def dualEnvelopingModule (τ : LieAntiInvolution K L) :
    Module (UniversalEnvelopingAlgebra K L) (Module.Dual K M) := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  exact envelopingModule (LieModule.toEnd K L (Module.Dual K M))

@[simp] theorem dualEnvelopingModule_ι (τ : LieAntiInvolution K L) (x : L)
    (φ : Module.Dual K M) (m : M) :
    (τ.dualEnvelopingModule (M := M)).smul (UniversalEnvelopingAlgebra.ι K x) φ m =
      φ ⁅τ.toLinearMap x,m⁆ := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  change (envelopingModule (LieModule.toEnd K L (Module.Dual K M))).smul _ _ _ = _
  rw [envelopingModule_ι_smul]
  exact τ.dual_lie_apply x φ m

end LieAntiInvolution
end BGG


