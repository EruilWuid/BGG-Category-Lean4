import BGG.Lie.FiniteRepresentationCartan
import BGG.Weight.ContragredientWeights
import BGG.Weight.Character

/-! Character coefficients of the ordinary contragredient dual. -/
noncomputable section
namespace BGG
variable {K H M : Type*} [Field K] [LieRing H] [LieAlgebra K H] [LieRing.IsNilpotent H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M] [Module.Finite K M]

/-- Ordinary duality negates weights and preserves their multiplicities. -/
theorem WeightSemisimple.weightCharacter_dual (hM : WeightSemisimple K H M)
    (ν : H →ₗ[K] K) :
    weightCharacter (M:=Module.Dual K M) ν = weightCharacter (M:=M) (-ν) := by
  classical
  obtain ⟨b,χ,hb⟩ := hM.exists_fin_weightBasis
  have hd : ∀ i h, ⁅h,b.dualBasis i⁆ = (-χ i) h • b.dualBasis i := by
    intro i h
    apply LinearMap.ext
    intro m
    simp only [Module.Dual.lie_apply, Module.Basis.dualBasis_apply,
      LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul]
    rw [basis_repr_lie b χ hb]
    ring
  rw [weightCharacter_eq_card_basis b.dualBasis (fun i => -χ i) hd ν,
    weightCharacter_eq_card_basis b χ hb (-ν)]
  simp only [neg_eq_iff_eq_neg]

end BGG

namespace BGG.FiniteRepresentation
open LieAlgebra.IsKilling
variable {K L M : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [Module.Finite K M]

/-- The ordinary dual character formula for every finite semisimple Lie algebra representation. -/
theorem weightCharacter_dual (ν : H →ₗ[K] K) :
    BGG.weightCharacter (M:=Module.Dual K M) ν = BGG.weightCharacter (M:=M) (-ν) :=
  (weightSemisimple (M:=M) H).weightCharacter_dual ν

end BGG.FiniteRepresentation
