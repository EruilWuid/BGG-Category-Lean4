import BGG.CategoryO.Duality
import BGG.Weight.RestrictedDualSimple
import BGG.Verma.SimpleCharacter

noncomputable section
namespace BGG
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)

include hτ in
/-- Restricted duals of simple highest-weight quotients are simple. -/
theorem Verma.simpleQuotient_dual_simple (μ : H →ₗ[K] K) :
    letI := Verma.simpleLieRingModule H Δ μ
    letI := Verma.simpleLieModule H Δ μ
    letI := τ.dualLieRingModule (M := Verma.SimpleQuotient H Δ μ)
    letI := τ.dualLieModule (M := Verma.SimpleQuotient H Δ μ)
    letI := τ.weightDualEnvelopingModule (M := Verma.SimpleQuotient H Δ μ) H (adjoint_weightSemisimple H)
    IsSimpleModule (UniversalEnvelopingAlgebra K L)
      (τ.weightDualSubmodule (M := Verma.SimpleQuotient H Δ μ) H (adjoint_weightSemisimple H)) := by
  letI := Verma.simpleLieRingModule H Δ μ
  letI := Verma.simpleLieModule H Δ μ
  have hO := Verma.simpleQuotient_isInCategoryO H Δ μ
  letI : ∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace (Verma.SimpleQuotient H Δ μ) χ) :=
    hO.weightSpace_finite H Δ
  apply τ.weightDual_isSimpleModule H (adjoint_weightSemisimple H) hτ hO.2.1
  rw [envelopingModule_roundtrip]
  exact Verma.simpleQuotient_isSimple H Δ μ




include hτ in
/-- A simple highest-weight module is isomorphic to its actual restricted dual. -/
theorem Verma.simpleQuotient_dual_equiv (μ : H →ₗ[K] K) :
    letI := Verma.simpleLieRingModule H Δ μ
    letI := Verma.simpleLieModule H Δ μ
    letI := τ.dualLieRingModule (M := Verma.SimpleQuotient H Δ μ)
    letI := τ.dualLieModule (M := Verma.SimpleQuotient H Δ μ)
    letI := τ.weightDualEnvelopingModule (M := Verma.SimpleQuotient H Δ μ) H (adjoint_weightSemisimple H)
    Nonempty ((τ.weightDualSubmodule (M := Verma.SimpleQuotient H Δ μ) H (adjoint_weightSemisimple H))
      ≃ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ μ) := by
  letI := Verma.simpleLieRingModule H Δ μ
  letI := Verma.simpleLieModule H Δ μ
  letI := τ.dualLieRingModule (M := Verma.SimpleQuotient H Δ μ)
  letI := τ.dualLieModule (M := Verma.SimpleQuotient H Δ μ)
  let W := τ.weightDualSubmodule (M := Verma.SimpleQuotient H Δ μ) H (adjoint_weightSemisimple H)
  letI := τ.weightDualEnvelopingModule (M := Verma.SimpleQuotient H Δ μ) H (adjoint_weightSemisimple H)
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L W)
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L W)).symm
  letI := Verma.simpleQuotient_dual_simple H Δ τ hτ μ
  have hO := Verma.simpleQuotient_isInCategoryO H Δ μ
  have hW := hO.weightDual H Δ τ hτ
  obtain ⟨ν, ⟨e⟩⟩ := hW.exists_simpleQuotient_equiv H Δ
  letI := Verma.simpleLieRingModule H Δ ν
  letI := Verma.simpleLieModule H Δ ν
  let f : W →ₗ⁅K,L⁆ Verma.SimpleQuotient H Δ ν := {
    toLinearMap := e.toLinearMap.restrictScalars K
    map_lie' := by
      intro x m
      change e (⁅x,m⁆) = UniversalEnvelopingAlgebra.ι K x • e m
      change e (LieModule.toEnd K L W x m) = _
      rw [← envelopingModule_ι_smul (LieModule.toEnd K L W)]
      exact e.map_smul _ _ }
  have hc (χ : H →ₗ[K] K) :
      weightCharacter (M := Verma.SimpleQuotient H Δ μ) χ =
        weightCharacter (M := Verma.SimpleQuotient H Δ ν) χ := by
    letI := hO.weightSpace_finite H Δ χ
    have he := τ.weightDualWeight_character H hτ hO.2.1 (adjoint_weightSemisimple H) χ
    let g := weightSpaceMap (f.restrictLie H) χ
    have hg : Function.Bijective g := ⟨fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h)),
      weightSpaceMap_surjective (τ.weightDual_weightSemisimple H (adjoint_weightSemisimple H))
        (f.restrictLie H) e.surjective χ⟩
    exact he.symm.trans (LinearEquiv.ofBijective g hg).finrank_eq
  have hμν : WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) μ ν := by
    by_contra hn
    have hz := Verma.simple_character_eq_zero_of_not_le H Δ ν μ hn
    rw [← hc μ, Verma.simple_character_highest] at hz
    exact one_ne_zero hz
  have hνμ : WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) ν μ := by
    by_contra hn
    have hz := Verma.simple_character_eq_zero_of_not_le H Δ μ ν hn
    rw [hc ν, Verma.simple_character_highest] at hz
    exact one_ne_zero hz
  have hν : ν = μ := weightLE_antisymm Δ.linearIndepOn_root hνμ hμν
  subst ν
  exact ⟨e⟩
end BGG


