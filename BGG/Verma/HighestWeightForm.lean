import BGG.Verma.ShapovalovForm
import BGG.Enveloping.ContravariantQuotient

/-! Actual normalized contravariant forms on all nonzero highest-weight quotients. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
  (N : Submodule (UniversalEnvelopingAlgebra K L) (Space H Δ μ)) (hN : N ≠ ⊤)
local notation "τ" => Chevalley.rootAntiInvolution H Δ

include hN in
/-- Every proper Verma submodule lies in the radical of the constructed Shapovalov form. -/
theorem proper_le_shapovalov_radical : N ≤ (shapovalovForm H Δ μ).contravariant.radical := by
  rw [shapovalovForm_radical]
  exact le_sSup hN

/-- The actual normalized form on every proper Verma quotient, with no form supplied as input. -/
def highestWeightQuotientForm : ContravariantForm (M := Space H Δ μ ⧸ N) τ :=
  (shapovalovForm H Δ μ).quotient N (proper_le_shapovalov_radical H Δ μ N hN)

@[simp] theorem highestWeightQuotientForm_mk (v w : Space H Δ μ) :
    (highestWeightQuotientForm H Δ μ N hN).bilin (N.mkQ v) (N.mkQ w) =
      shapovalovBilin H Δ μ v w := rfl

/-- The distinguished highest vector has self-pairing one in every proper quotient. -/
@[simp] theorem highestWeightQuotientForm_generator :
    (highestWeightQuotientForm H Δ μ N hN).bilin
      (N.mkQ (generator H Δ μ)) (N.mkQ (generator H Δ μ)) = 1 :=
  shapovalovBilin_generator H Δ μ

/-- The constructed quotient form is nonzero. -/
theorem highestWeightQuotientForm_ne_zero :
    (highestWeightQuotientForm H Δ μ N hN).bilin ≠ 0 := by
  intro hz
  have he := highestWeightQuotientForm_generator H Δ μ N hN
  rw [hz] at he
  simp at he

include hN in
/-- The normalization also directly witnesses nonvanishing of the highest-vector class. -/
theorem highestWeightQuotientForm_generator_ne_zero : N.mkQ (generator H Δ μ) ≠ 0 := by
  intro hz
  have he := highestWeightQuotientForm_generator H Δ μ N hN
  rw [hz] at he
  simp at he

/-- Every contravariant bilinear form on a proper highest-weight quotient is the scalar
multiple of the constructed normalized form given by its highest-vector self-pairing. -/
theorem highestWeightQuotientForm_eq_smul
    (B : LinearMap.BilinForm K (Space H Δ μ ⧸ N)) (hB : IsContravariant τ B) :
    B = B (N.mkQ (generator H Δ μ)) (N.mkQ (generator H Δ μ)) •
      (highestWeightQuotientForm H Δ μ N hN).bilin := by
  have he := quotient_contravariant_eq_smul H Δ μ τ
    (Chevalley.rootAntiInvolution_cartan H Δ) N.mkQ N.mkQ_surjective
    B (highestWeightQuotientForm H Δ μ N hN).bilin hB
    (highestWeightQuotientForm H Δ μ N hN).contravariant
    (by rw [highestWeightQuotientForm_generator]; exact one_ne_zero)
  simpa only [highestWeightQuotientForm_generator, div_one] using he

/-- In particular the normalized contravariant bilinear form is unique. -/
theorem highestWeightQuotientForm_unique
    (B : LinearMap.BilinForm K (Space H Δ μ ⧸ N)) (hB : IsContravariant τ B)
    (hnorm : B (N.mkQ (generator H Δ μ)) (N.mkQ (generator H Δ μ)) = 1) :
    B = (highestWeightQuotientForm H Δ μ N hN).bilin := by
  rw [highestWeightQuotientForm_eq_smul H Δ μ N hN B hB, hnorm, one_smul]

include hN in
/-- Existence and uniqueness of the normalized form on every actual proper highest-weight quotient. -/
theorem existsUnique_highestWeightQuotientForm :
    ∃! B : LinearMap.BilinForm K (Space H Δ μ ⧸ N), IsContravariant τ B ∧
      B (N.mkQ (generator H Δ μ)) (N.mkQ (generator H Δ μ)) = 1 := by
  refine ⟨(highestWeightQuotientForm H Δ μ N hN).bilin,
    ⟨(highestWeightQuotientForm H Δ μ N hN).contravariant,
      highestWeightQuotientForm_generator H Δ μ N hN⟩, ?_⟩
  intro B hB
  exact highestWeightQuotientForm_unique H Δ μ N hN B hB.1 hB.2
/-- The radical is exactly the image of the Verma module's unique maximal proper submodule. -/
theorem highestWeightQuotientForm_radical :
    (highestWeightQuotientForm H Δ μ N hN).contravariant.radical =
      (maximalSubmodule H Δ μ).map N.mkQ := by
  rw [highestWeightQuotientForm, ContravariantForm.quotient_radical_eq_map,
    shapovalovForm_radical]

/-- A proper highest-weight quotient carries a nondegenerate normalized form precisely
when it is the canonical simple quotient. -/
theorem highestWeightQuotientForm_nondegenerate_iff :
    (highestWeightQuotientForm H Δ μ N hN).bilin.Nondegenerate ↔ N = maximalSubmodule H Δ μ := by
  rw [highestWeightQuotientForm, ContravariantForm.quotient_nondegenerate_iff,
    shapovalovForm_radical]

/-- The actual normalized symmetric contravariant form on the canonical simple highest-weight module. -/
def simpleContravariantForm : ContravariantForm (M := SimpleQuotient H Δ μ) τ :=
  highestWeightQuotientForm H Δ μ (maximalSubmodule H Δ μ) (maximalSubmodule_isCoatom H Δ μ).ne_top

@[simp] theorem simpleContravariantForm_generator :
    (simpleContravariantForm H Δ μ).bilin
      ((maximalSubmodule H Δ μ).mkQ (generator H Δ μ))
      ((maximalSubmodule H Δ μ).mkQ (generator H Δ μ)) = 1 :=
  highestWeightQuotientForm_generator H Δ μ _ _

/-- The simple highest-weight module has an actual nondegenerate contravariant form. -/
theorem simpleContravariantForm_nondegenerate : (simpleContravariantForm H Δ μ).bilin.Nondegenerate :=
  (highestWeightQuotientForm_nondegenerate_iff H Δ μ _ _).mpr rfl

end BGG.Verma

