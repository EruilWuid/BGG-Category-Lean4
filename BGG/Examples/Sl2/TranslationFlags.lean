import BGG.Examples.Sl2.TranslationWeights
import BGG.CategoryO.TranslationHomological

/-! Translate an actual Verma in rank one. Every retained weight of the
finite string supplies a factor once. -/
set_option Elab.async false
noncomputable section
namespace BGG.Sl2.Translation
open Module LieAlgebra LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryTheory CategoryTheory.Limits BGG.CategoryO BGG.Weight
open BGG.TranslationFunctors BGG.TranslationVermaFiltration
open scoped Classical ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "H" => diagonalSubalgebra
local notation "Δ" => standardBase
local notation "U" => BGG.Sl2.Verma.U
local notation "w" => diagonalWeight
local notation "Wt" => diagonalSubalgebra →ₗ[ℂ] ℂ
local notation "s₁" => weylSimple H Δ simpleIndex
local notation "cc" => Center.centralCharacter H Δ
local notation "C" => CentralCategory H Δ
local notation "J" => centralCategoryToO H Δ
local notation "T" => translation H Δ
local notation "V" => BGG.Verma.Space H Δ
local notation "L₀" => BGG.Verma.SimpleQuotient H Δ
local notation "ω" => w (-1)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable (m : ℕ)
local notation "hiWt" => w (m : ℂ)
local notation "loWt" => w (-(m : ℂ)-2)

attribute [local instance] BGG.Verma.simpleLieRingModule BGG.Verma.simpleLieModule

theorem string_factor (k : ℕ) (η : Wt) :
    factorCharacter H Δ (L₀ (w k)) η = if ∃ j, stringWeight k j = η then 1 else 0 := by
  rw [TranslationIntegralFacet.factorCharacter_simple H Δ _ _ (dominant_nat k)]
  have he := simple_character k η
  change (weightCharacter (M := L₀ (w k)) η : ℤ) = _ at he
  split_ifs at he ⊢ <;> omega

theorem translated_flag (x y : Wt) (h : Center.IntegralWeight H Δ (y-x))
    (k : ℕ) (hk : representative H Δ x y h = w k) (η : Wt) (hη : cc η = cc x) :
    ∃ F : VermaFiltration (M:=((T x y h).obj (blockVerma H Δ (cc x) η hη)).obj) H Δ,
      ∀ ν, F.multiplicity ν =
        if cc ν = cc y ∧ (∃ j, stringWeight k j = ν-η) then 1 else 0 := by
  let a := representative H Δ x y h
  let hd := representative_dominant H Δ x y h
  let := BGG.Verma.simpleQuotient_finite_of_dominantIntegral H Δ a hd
  obtain ⟨F,hF⟩ := TranslationVermaFiltration.exists_flag H Δ (L₀ a) (cc x) (cc y) η hη
  refine ⟨F,?_⟩
  intro ν
  have he : factorCharacter H Δ (L₀ a) (ν-η) =
      if ∃ j, stringWeight k j = ν-η then 1 else 0 := by
    rw [show a = w k from hk,string_factor]
  rw [hF,he]
  by_cases hc : cc ν = cc y
  · simp [hc]
  · have hn : (cc y : _ → ℂ) ≠ (cc ν : _ → ℂ) := fun e => hc (AlgHom.ext (congrFun e.symm))
    simp [hc,hn]

theorem translated_multiplicity (x y : Wt) (h : Center.IntegralWeight H Δ (y-x))
    (k : ℕ) (hk : representative H Δ x y h = w k) (η : Wt) (hη : cc η = cc x) (ν : Wt) :
    vermaMultiplicity H Δ ((T x y h).obj (blockVerma H Δ (cc x) η hη)).property.1 ν =
      if cc ν = cc y ∧ (∃ j, stringWeight k j = ν-η) then 1 else 0 := by
  obtain ⟨F,hF⟩ := translated_flag x y h k hk η hη
  rw [F.vermaMultiplicity_eq_vector H Δ _,F.multiplicityVector_apply,hF]
  split_ifs <;> rfl

theorem bottom_in_string (k : ℕ) : ∃ j, stringWeight k j = w (-(k:ℂ)) := by
  refine ⟨⟨k,Nat.lt_succ_self _⟩,?_⟩
  change w ((k:ℂ)-2*(k:ℂ)) = _
  congr 1
  ring

theorem zero_in_even_string (k : ℕ) : ∃ j, stringWeight (2*k) j = 0 := by
  refine ⟨⟨k,by omega⟩,?_⟩
  apply weight_ext
  rw [stringWeight,diagonalWeight_h,LinearMap.zero_apply]
  simp

end BGG.Sl2.Translation
