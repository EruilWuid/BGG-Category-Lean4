import BGG.Verma.ContravariantUniqueness
import BGG.Center.TransposeProjection
import BGG.Center.FilteredProjection
import BGG.Verma.PBW
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! The normalized Shapovalov form on the actual Verma relation quotient. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling MulOpposite BGG.Lie.RootTriangular BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "I" => relationIdeal (highestWeightRelations H (nPos H Δ) μ)

/-- The weight evaluation of the actual Cartan projection. -/
def shapovalovFunctional : U →ₗ[K] K :=
  (Center.cartanEvaluation H Δ μ).toLinearMap.comp (Center.harishChandraProjection H Δ)

/-- The scalar projection has the Borel character relation in every right context. -/
theorem shapovalovFunctional_mul_borel (u : U) (y : bPos H Δ) :
    shapovalovFunctional H Δ μ (u * UniversalEnvelopingAlgebra.ι K (y:L)) =
      borelCharacter H Δ μ y * shapovalovFunctional H Δ μ u := by
  change Center.cartanEvaluation H Δ μ
    (Center.harishChandraProjection H Δ (u * UniversalEnvelopingAlgebra.ι K (y:L))) = _
  rw [Center.harishChandraProjection_mul_borel, map_mul, Center.cartanEvaluation_iota]
  change _ * μ (BGG.Lie.Triangular.cartanProjection (generatorBasis H Δ) y) = _
  exact mul_comm _ _

/-- The defining highest-weight relations hold after arbitrary left multiplication. -/
theorem shapovalovFunctional_relations (u : U) (i : nPos H Δ ⊕ H) :
    shapovalovFunctional H Δ μ (u * (highestWeightRelations H (nPos H Δ) μ i).1) =
      (highestWeightRelations H (nPos H Δ) μ i).2 • shapovalovFunctional H Δ μ u := by
  cases i with
  | inl x =>
    have he := shapovalovFunctional_mul_borel H Δ μ u
      (BGG.Lie.Triangular.positiveToBorel (generatorBasis H Δ) x)
    simp only [borelCharacter, BGG.Lie.Triangular.borelCharacter_positive, zero_mul] at he
    change shapovalovFunctional H Δ μ (u * UniversalEnvelopingAlgebra.ι K (x:L)) = 0 at he
    simpa only [highestWeightRelations, zero_smul] using he
  | inr h =>
    have he := shapovalovFunctional_mul_borel H Δ μ u
      (BGG.Lie.Triangular.cartanToBorel (generatorBasis H Δ) h)
    simp only [borelCharacter, BGG.Lie.Triangular.borelCharacter_cartan] at he
    change shapovalovFunctional H Δ μ (u * UniversalEnvelopingAlgebra.ι K (h:L)) =
      μ h * shapovalovFunctional H Δ μ u at he
    simpa only [highestWeightRelations, smul_eq_mul] using he

/-- Every right defining relation is killed in the second slot of the actual scalar pairing. -/
theorem shapovalov_relations_right (u : U) :
    (I).restrictScalars K ≤ LinearMap.ker (Shapovalov.scalarPairing H Δ μ u) := by
  apply relationIdeal_restrictScalars_le_ker
  intro a i
  change shapovalovFunctional H Δ μ
    (unop ((Chevalley.rootAntiInvolution H Δ).envelopingHom u) *
      (a * (highestWeightRelations H (nPos H Δ) μ i).1)) =
    (highestWeightRelations H (nPos H Δ) μ i).2 • shapovalovFunctional H Δ μ
      (unop ((Chevalley.rootAntiInvolution H Δ).envelopingHom u) * a)
  rw [← mul_assoc, shapovalovFunctional_relations]

/-- The actual defining ideal lies in the right radical. -/
theorem shapovalov_right_kernel :
    (I).restrictScalars K ≤ (Shapovalov.scalarPairing H Δ μ).flip.ker := by
  intro v hv
  apply LinearMap.ext
  intro u
  exact shapovalov_relations_right H Δ μ u hv

/-- Actual symmetry puts the same defining ideal in the left radical. -/
theorem shapovalov_left_kernel : (I).restrictScalars K ≤ (Shapovalov.scalarPairing H Δ μ).ker := by
  intro v hv
  apply LinearMap.ext
  intro u
  change Shapovalov.scalarPairing H Δ μ v u = 0
  rw [Shapovalov.scalarPairing_symmetric]
  exact shapovalov_relations_right H Δ μ u hv

/-- The actual scalar pairing descends in both variables to the actual Verma module. -/
def shapovalovBilin : LinearMap.BilinForm K (Space H Δ μ) :=
  LinearMap.liftQ₂ ((I).restrictScalars K) ((I).restrictScalars K)
    (Shapovalov.scalarPairing H Δ μ) (shapovalov_left_kernel H Δ μ) (shapovalov_right_kernel H Δ μ)

@[simp] theorem shapovalovBilin_mk (u v : U) :
    shapovalovBilin H Δ μ (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      Shapovalov.scalarPairing H Δ μ u v := rfl

theorem shapovalovBilin_symmetric (u v : Space H Δ μ) :
    shapovalovBilin H Δ μ u v = shapovalovBilin H Δ μ v u := by
  obtain ⟨a,rfl⟩ := (I).mkQ_surjective u
  obtain ⟨b,rfl⟩ := (I).mkQ_surjective v
  exact Shapovalov.scalarPairing_symmetric H Δ μ a b

theorem shapovalovBilin_isContravariant : IsContravariant τ (shapovalovBilin H Δ μ) := by
  intro a u v
  obtain ⟨b,rfl⟩ := (I).mkQ_surjective u
  obtain ⟨c,rfl⟩ := (I).mkQ_surjective v
  change Shapovalov.scalarPairing H Δ μ (a*b) c =
    Shapovalov.scalarPairing H Δ μ b (unop ((Chevalley.rootAntiInvolution H Δ).envelopingHom a) * c)
  exact Shapovalov.scalarPairing_isContravariant H Δ μ a b c

/-- The normalized symmetric contravariant form on the actual Verma module. -/
def shapovalovForm : ContravariantForm (M:=Space H Δ μ) τ where
  bilin := shapovalovBilin H Δ μ
  symmetric := shapovalovBilin_symmetric H Δ μ
  contravariant := shapovalovBilin_isContravariant H Δ μ

@[simp] theorem shapovalovBilin_generator :
    shapovalovBilin H Δ μ (generator H Δ μ) (generator H Δ μ) = 1 :=
  Shapovalov.scalarPairing_one_one H Δ μ

theorem shapovalovBilin_ne_zero : shapovalovBilin H Δ μ ≠ 0 := by
  intro hz
  have he := shapovalovBilin_generator H Δ μ
  rw [hz] at he
  simp at he

/-- The radical of the normalized actual Verma form is its unique maximal submodule. -/
theorem shapovalovForm_radical :
    (shapovalovForm H Δ μ).contravariant.radical = maximalSubmodule H Δ μ :=
  normalized_contravariant_radical_eq_maximalSubmodule H Δ μ
    (Chevalley.rootAntiInvolution H Δ) (Chevalley.rootAntiInvolution_cartan H Δ)
    (shapovalovForm H Δ μ) (shapovalovBilin_generator H Δ μ)

end BGG.Verma


