import BGG.CategoryO.RelativeBorelRestriction
import BGG.Verma.InductionCharacter

/-! The actual one-dimensional Cartan weight with trivial positive nilradical action. -/

noncomputable section

namespace BGG.RelativeBorel

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "Uᵇ" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "W" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- The one-dimensional module carries the actual Borel character. -/
def lineModule (μ : H →ₗ[K] K) : ModuleCat.{u} Uᵇ := by
  letI := CharacterQuotient.characterModule (Verma.borelCharacter H Δ μ)
  exact ModuleCat.of Uᵇ K

/-- The action of a Lie generator on the line is multiplication by its character. -/
theorem line_iota (μ : H →ₗ[K] K) (x : bPos H Δ) (r : lineModule H Δ μ) :
    (UniversalEnvelopingAlgebra.ι K x • r : lineModule H Δ μ) =
      Verma.borelCharacter H Δ μ x * (show K from r) := by
  let s : K := r
  change CharacterQuotient.character (Verma.borelCharacter H Δ μ) (UniversalEnvelopingAlgebra.ι K x) * s = _
  rw [CharacterQuotient.character_iota]

/-- Both scalar actions on the line are the ordinary field action. -/
theorem line_scalar (μ : H →ₗ[K] K) (a : K) (r : lineModule H Δ μ) :
    (a • r : lineModule H Δ μ) = a * (show K from r) := by
  let s : K := r
  change CharacterQuotient.character (Verma.borelCharacter H Δ μ) (algebraMap K Uᵇ a) * s = _
  rw [AlgHom.commutes]
  rfl

/-- Identify the line's scalar space with the ground field. -/
def lineScalars (μ : H →ₗ[K] K) : lineModule H Δ μ ≃ₗ[K] K where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r a := line_scalar H Δ μ r a

/-- The Borel character has the original value on the Cartan coordinate. -/
theorem line_character_cartan (μ : H →ₗ[K] K) (h : cartan H Δ) :
    Verma.borelCharacter H Δ μ h.val = restrictWeight H Δ μ h := by
  change Verma.borelCharacter H Δ μ (BorelFlag.cartanInclusion H Δ ((cartanEquiv H Δ).symm h)) =
    μ ((cartanEquiv H Δ).symm h)
  exact Lie.Triangular.borelCharacter_cartan (generatorBasis H Δ) μ ((cartanEquiv H Δ).symm h)

/-- The line is an actual object of the relative Borel category. -/
def line (μ : H →ₗ[K] K) : W := by
  refine ⟨lineModule H Δ μ,?_⟩
  change WeightSemisimple K (cartan H Δ) (lineModule H Δ μ)
  apply top_unique
  intro r _
  have hr : r ∈ LieModule.weightSpace (lineModule H Δ μ) (restrictWeight H Δ μ) := by
    rw [LieModule.mem_weightSpace]
    intro h
    change UniversalEnvelopingAlgebra.ι K h.val • r = restrictWeight H Δ μ h • r
    rw [line_iota,line_scalar,line_character_cartan]
  exact (le_iSup (fun χ : cartan H Δ →ₗ[K] K => LieModule.weightSpace (lineModule H Δ μ) χ)
    (restrictWeight H Δ μ)) hr

end BGG.RelativeBorel