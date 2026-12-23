import BGG.CategoryO.JointSpecialization

/-! Section 7.10 on a possibly singular or nonintegral source block.
The transition matrix is computed by adding along fibers, with zero
row sum for each simple module killed by translation. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationBlockClasses
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetBlock JointFamilies
open TranslationVermaFiltration
open Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "χ" => Center.centralCharacter H Δ
local notation "B₀" => RationalRootBaseTransport.base (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "dot" => Center.dotAction H Δ
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
local notation "B" => TranslationRootCosetBlock.Block H Δ
local notation "propB" => TranslationRootCosetBlock.property H Δ
local notation "J" => centralCategoryToO H Δ
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
local notation "S" => TranslationIntegralEquivalence.orbitSimple H Δ

attribute [local instance] TranslationHomological.translation_left TranslationHomological.translation_right
variable (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
local notation "F" => translation H Δ lam mu h
local notation "Dλ" => representative H Δ lam mu h
local notation "q" => rootCosetOf H

open TranslationRootCosetSurvival
local notation "Iλ" => Labels H Δ lam
local notation "Iμ" => Labels H Δ mu
local notation "π" => weightMap H Δ lam mu h
local notation "T" => push H Δ lam mu h
local notation "w₀" => representativeAt H Δ lam
variable (C : (system H (lam+Center.rho H Δ)).Base) (hf : InFace H Δ lam mu C)


include hf in
theorem verma_coordinates (a : KZero H Δ lam) (y : Iμ) :
    (vermaBasis H Δ mu).repr (T a) y =
      ∑ z : Iλ with π z = y, (vermaBasis H Δ lam).repr a z := by
  have he := congrArg (push H Δ lam mu h) ((vermaBasis H Δ lam).sum_repr a)
  simp only [map_sum,map_zsmul,push_verma H Δ lam mu h C hf] at he
  rw [← he]
  change (vermaBasis H Δ mu).coord y _ = _
  rw [map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  rw [map_zsmul,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  by_cases hv : π z = y
  · simp [hv]
  · simp [hv]

include hf in
theorem fiber_sum (x : Iλ) (y : Iμ) :
    (if MaximalInFiber H Δ lam mu (w₀ x) then coefficient H Δ mu (π x) y else 0) =
      ∑ z : Iλ with π z = y, coefficient H Δ lam x z := by
  have he := verma_coordinates H Δ lam mu h C hf (simpleBasis H Δ lam x) y
  rw [push_simple H Δ lam mu h C hf] at he
  simp only [coefficient_eq]
  by_cases hx : MaximalInFiber H Δ lam mu (w₀ x)
  · rw [ite_eq_left hx] at he ⊢
    exact he
  · rw [ite_eq_right hx,map_zero,Finsupp.zero_apply] at he
    rwa [ite_eq_right hx]

include hf in
theorem character_fiber_sum (x : Iλ) (hx : MaximalInFiber H Δ lam mu (w₀ x)) (y : Iμ) :
    (vermaCharacterBasis H Δ).repr (simpleCharacterBasis H Δ (π x).val) y.val =
      ∑ z : Iλ with π z = y,
        (vermaCharacterBasis H Δ).repr (simpleCharacterBasis H Δ x.val) z.val := by
  have he := fiber_sum H Δ lam mu h C hf x y
  rw [ite_eq_left hx] at he
  exact he

include hf in
theorem same_facet_coefficient (D : (system H (mu+ρ)).Base) (hr : InFace H Δ mu lam D)
    (x y : Iλ) :
    coefficient H Δ mu (π x) (π y) = coefficient H Δ lam x y := by
  let r := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let e := weights H Δ lam mu C D h r hf hr
  have hsurv : MaximalInFiber H Δ lam mu (w₀ x) := by
    intro v _ he
    exact TranslationRootCosetFaceSign.dot_eq_target_of_source H Δ mu lam D hr v _ he
  have hs := fiber_sum H Δ lam mu h C hf x (π y)
  rw [ite_eq_left hsurv,Finset.sum_eq_single y] at hs
  · exact hs
  · intro z hz hne
    exact False.elim (hne (e.injective (Finset.mem_filter.mp hz).2))
  · simp

include hf in
theorem push_surjective : Function.Surjective (T) := by
  intro t
  have hs := weightMap_surjective H Δ lam mu h C hf
  choose f hf' using hs
  refine ⟨∑ y : Iμ, ((vermaBasis H Δ mu).repr t y) • vermaBasis H Δ lam (f y),?_⟩
  simp only [map_sum,map_zsmul,push_verma H Δ lam mu h C hf,hf',Basis.sum_repr]

end BGG.TranslationBlockClasses
