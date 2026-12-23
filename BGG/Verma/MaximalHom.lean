import BGG.Verma.SimpleCharacter
import BGG.CategoryO.Subobjects
import BGG.Enveloping.Noetherian

/-! The maximal proper Verma submodule has no map to its own simple head. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling LieModule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

/-- Humphreys 3.1(d): the highest weight is absent from the maximal kernel,
so every map from that kernel to the simple head is zero. -/
theorem maximal_hom_self_simple_eq_zero
    (f : maximalSubmodule H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] SimpleQuotient H Δ μ) :
    f = 0 := by
  letI := enveloping_isNoetherianRing (K:=K) (L:=L)
  letI := lieRingModule H Δ μ
  letI := lieModule H Δ μ
  letI := simpleLieRingModule H Δ μ
  letI := simpleLieModule H Δ μ
  let Q := maximalSubmodule H Δ μ
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=Q)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=Q)
  letI := simpleQuotient_isSimple H Δ μ
  by_contra hf
  have hs : Function.Surjective f := LinearMap.surjective_of_ne_zero hf
  have hw := ((isInCategoryO H Δ μ).submodule Q).2.1
  have hy : simpleGenerator H Δ μ ∈ weightSpace (SimpleQuotient H Δ μ) μ :=
    (mem_weightSpace _ _).mpr (simpleGenerator_weight H Δ μ)
  obtain ⟨z,hz,hfz⟩ := exists_weight_preimage hw
    ((envelopingLinearMapToLie f).restrictLie H) hs μ hy
  have hz' : z.val ∈ weightSpace (Space H Δ μ) μ := by
    rw [mem_weightSpace] at hz ⊢
    intro h
    exact congrArg Subtype.val (hz h)
  have hz0 := CyclicWeight.proper_weight_eq_zero
    (HighestWeightQuotient.cyclic H (nPos H Δ) μ) μ
    (highestWeightSpace_eq_span H Δ μ) Q (maximalSubmodule_isCoatom H Δ μ).ne_top
    z.property hz'
  have hz0' : z = 0 := Subtype.ext hz0
  apply simpleGenerator_ne_zero H Δ μ
  exact hfz.symm.trans (by rw [hz0', map_zero])
end BGG.Verma

