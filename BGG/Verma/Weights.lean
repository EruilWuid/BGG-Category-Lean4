import BGG.Verma.PBW
import BGG.Enveloping.PBW.Weights

/-! Ordinary weights and finite weight spaces of the actual semisimple Verma module. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

/-- The explicitly restricted U(g)-action on the Verma module. -/
@[instance_reducible] def lieRingModule : LieRingModule L (Space H Δ μ) :=
  BGG.lieRingModuleOfEnveloping (k := K) (g := L) (M := Space H Δ μ)
attribute [local instance] lieRingModule

@[instance_reducible] def lieModule : LieModule K L (Space H Δ μ) :=
  BGG.lieModuleOfEnveloping (k := K) (g := L) (M := Space H Δ μ)
attribute [local instance] lieModule

/-- The weight of a negative PBW monomial applied to the highest-weight generator. -/
def monomialWeight (w : PBW.OrderedWord (finrank K (nNeg H Δ))) : H →ₗ[K] K :=
  μ + negativeWordWeight H Δ w.val

theorem monomialBasis_weight (w : PBW.OrderedWord (finrank K (nNeg H Δ))) (h : H) :
    ⁅h, monomialBasis H Δ μ w⁆ =
      monomialWeight H Δ μ w h • monomialBasis H Δ μ w := by
  change UniversalEnvelopingAlgebra.ι K (h : L) • monomialBasis H Δ μ w = _
  rw [monomialBasis_apply]
  exact negativeWord_smul_generator_weight H Δ μ h w.val

/-- Verma modules are ordinary Cartan weight modules. -/
theorem weightSemisimple : BGG.WeightSemisimple K H (Space H Δ μ) :=
  BGG.weightSemisimple_of_basis (monomialBasis H Δ μ) (monomialWeight H Δ μ)
    (monomialBasis_weight H Δ μ)

theorem monomialWeight_finite_fiber (χ : H →ₗ[K] K) :
    {w : PBW.OrderedWord (finrank K (nNeg H Δ)) | monomialWeight H Δ μ w = χ}.Finite := by
  have hf := finite_negativeWordWeight_fiber H Δ (χ - μ)
  have hp := hf.preimage (f := fun w : PBW.OrderedWord (finrank K (nNeg H Δ)) => w.val)
    Subtype.val_injective.injOn
  convert hp using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, monomialWeight, negativeWordWeight]
  simp only [eq_sub_iff_add_eq, add_comm]

/-- Every ordinary Verma weight space is finite dimensional. -/
theorem weightSpace_finite (χ : H →ₗ[K] K) :
    Module.Finite K (LieModule.weightSpace (Space H Δ μ) χ) :=
  BGG.finiteDimensional_weightSpace_of_basis (monomialBasis H Δ μ) (monomialWeight H Δ μ)
    (monomialBasis_weight H Δ μ) χ (monomialWeight_finite_fiber H Δ μ χ)

/-- The unique empty ordered PBW word. -/
def emptyWord : PBW.OrderedWord (finrank K (nNeg H Δ)) := ⟨[], List.sortedLE_iff_pairwise.mpr (by simp)⟩

@[simp] theorem monomialBasis_empty : monomialBasis H Δ μ (emptyWord H Δ) = generator H Δ μ := by
  rw [monomialBasis_apply]
  simp [emptyWord, negativeWord]

theorem monomialWeight_eq_highest_iff (w : PBW.OrderedWord (finrank K (nNeg H Δ))) :
    monomialWeight H Δ μ w = μ ↔ w = emptyWord H Δ := by
  change μ + (w.val.map (negativeRootWeight H Δ)).sum = μ ↔ _
  rw [add_eq_left, negativeRootWeight_list_sum_eq_zero_iff]
  exact ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩

/-- The highest-weight space is spanned by the distinguished nonzero generator. -/
theorem highestWeightSpace_eq_span :
    (LieModule.weightSpace (Space H Δ μ) μ).toSubmodule =
      Submodule.span K {generator H Δ μ} := by
  rw [BGG.weightSpace_eq_span_basis (monomialBasis H Δ μ) (monomialWeight H Δ μ)
    (monomialBasis_weight H Δ μ)]
  have hs : {w : PBW.OrderedWord (finrank K (nNeg H Δ)) | monomialWeight H Δ μ w = μ} =
      {emptyWord H Δ} := by
    ext w
    exact monomialWeight_eq_highest_iff H Δ μ w
  rw [hs, Set.image_singleton, monomialBasis_empty]

/-- The highest weight occurs with multiplicity exactly one. -/
theorem highestWeightSpace_finrank :
    finrank K (LieModule.weightSpace (Space H Δ μ) μ) = 1 := by
  change finrank K (LieModule.weightSpace (Space H Δ μ) μ).toSubmodule = 1
  rw [highestWeightSpace_eq_span, finrank_span_singleton (generator_ne_zero H Δ μ)]

end BGG.Verma



