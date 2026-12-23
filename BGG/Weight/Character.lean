import BGG.Enveloping.PBW.Weights
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Coefficient functions of formal weight characters. -/
noncomputable section
namespace BGG
open Module
variable {K H M I : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]

/-- Formal character coefficients; their representation-theoretic use assumes finite weight spaces. -/
def weightCharacter : (H →ₗ[K] K) → ℕ := fun χ => finrank K (LieModule.weightSpace M χ)

/-- For a homogeneous basis, each character coefficient counts basis vectors of that weight. -/
theorem weightCharacter_eq_card_basis (b : Basis I K M) (χ : I → H →ₗ[K] K)
    (hb : ∀ i h, ⁅h, b i⁆ = χ i h • b i) (ψ : H →ₗ[K] K) :
    weightCharacter (M := M) ψ = Nat.card {i : I // χ i = ψ} := by
  classical
  change finrank K (LieModule.weightSpace M ψ).toSubmodule = _
  rw [weightSpace_eq_span_basis b χ hb ψ]
  have he : b '' {i | χ i = ψ} = Set.range (fun i : {i : I // χ i = ψ} => b i) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, i.property, rfl⟩
  rw [he]
  exact finrank_eq_nat_card_basis
    (Basis.span (b.linearIndependent.comp _ Subtype.val_injective))

end BGG
