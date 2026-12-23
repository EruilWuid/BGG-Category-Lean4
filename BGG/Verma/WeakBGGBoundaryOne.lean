import BGG.Verma.WeakBGGTerms
import BGG.Verma.TensorIdentityUniversal

noncomputable section
namespace BGG.Verma.WeakBGGBoundaryOne
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "Q" => BGG.Lie.BorelQuotient.Space H Δ

theorem borel_kills (x : bPos H Δ) :
    UniversalEnvelopingAlgebra.ι K (x : L) • generator H Δ 0 = 0 := by
  rw [borel_generator_relation]
  change (0 : K) • generator H Δ 0 = 0
  exact zero_smul _ _

def action : L →ₗ[K] Space H Δ 0 where
  toFun x := UniversalEnvelopingAlgebra.ι K x • generator H Δ 0
  map_add' x y := by rw [map_add, add_smul]
  map_smul' r x := by rw [map_smul, smul_assoc]; rfl

def fiberMap : Q →ₗ[K] Space H Δ 0 :=
  (bPos H Δ).toSubmodule.liftQ (action H Δ)
    (by intro x hx; exact borel_kills H Δ ⟨x, hx⟩)

theorem fiberMap_lie (b : bPos H Δ) (q : Q) :
    fiberMap H Δ ⁅b, q⁆ = UniversalEnvelopingAlgebra.ι K (b : L) • fiberMap H Δ q := by
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    change UniversalEnvelopingAlgebra.ι K ⁅(b : L), x⁆ • generator H Δ 0 = _
    rw [(UniversalEnvelopingAlgebra.ι K).map_lie, Ring.lie_def, sub_smul,
      mul_smul, mul_smul, borel_kills, smul_zero, sub_zero]
    rfl

local instance quotientModule : Module (UniversalEnvelopingAlgebra K (bPos H Δ)) Q :=
  envelopingModule (LieModule.toEnd K (bPos H Δ) Q)
local instance quotientTower : IsScalarTower K (UniversalEnvelopingAlgebra K (bPos H Δ)) Q :=
  envelopingModule_isScalarTower (LieModule.toEnd K (bPos H Δ) Q)

def boundary : Induction.Space (V := Q) (PBW.envelopingMap (bPos H Δ).incl) →ₗ[
    UniversalEnvelopingAlgebra K L] Space H Δ 0 :=
  Induction.universal _ (fiberMap H Δ)
    (Induction.equivariant_of_iota _ _ (by
      intro b q
      change fiberMap H Δ ((envelopingModule (LieModule.toEnd K (bPos H Δ) Q)).smul _ q) = _
      rw [envelopingModule_ι_smul]
      exact fiberMap_lie H Δ b q))

theorem boundary_tensor (a : UniversalEnvelopingAlgebra K L) (x : L) :
    boundary H Δ (Induction.tensor _ a (BGG.Lie.BorelQuotient.quotientMap H Δ x)) =
      a • (UniversalEnvelopingAlgebra.ι K x • generator H Δ 0) := rfl

end BGG.Verma.WeakBGGBoundaryOne
