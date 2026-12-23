import BGG.Examples.Sl2.TranslationBlocks
import BGG.Examples.Sl2.TranslationFlags

/-! In the rank one regular block translation to the wall identifies
the two Verma modules, and retains the lower simple. -/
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
variable (up : Bool)
local notation "F" => intoWall m up
local notation "R" => outOfWall m up
local notation "Vhi" => upperVerma m up
local notation "Vlo" => lowerVerma m up
local notation "Shi" => upperSimple m up
local notation "Slo" => lowerSimple m up
local notation "Pr" => largeCover m up
local notation "Θ" => crossing m up
local notation "Sh" => shuffling m up


theorem plus_shift : hiWt - ω = w ((m+1:ℕ):ℂ) := by
  apply weight_ext
  rw [LinearMap.sub_apply,diagonalWeight_h,diagonalWeight_h,diagonalWeight_h]
  push_cast
  ring

theorem minus_shift : loWt - ω = w (-((m+1:ℕ):ℂ)) := by
  apply weight_ext
  rw [LinearMap.sub_apply,diagonalWeight_h,diagonalWeight_h,diagonalWeight_h]
  push_cast
  ring

theorem retained_wall (η : Wt) (hη : cc η = cc (source m up))
    (hs : ∃ j, stringWeight (m+1) j = ω-η) :
    Nonempty ((F).obj (blockVerma H Δ _ η hη) ≅ wallVerma) := by
  obtain ⟨G,hG⟩ := translated_flag (source m up) (ω) (source_integral m up) _
    (to_wall_representative m up) η hη
  have hone : G.multiplicity (ω) = 1 := (hG _).trans (ite_eq_left ⟨rfl,hs⟩)
  have hother (ν : Wt) (hν : ν ≠ ω) : G.multiplicity ν = 0 := by
    rw [hG]
    exact ite_eq_right (fun he => hν ((wall_fiber ν).mp he.1))
  obtain ⟨e⟩ := singletonFlag G (ω) hone hother
  exact ⟨ObjectProperty.isoMk _ e.toModuleIso⟩

theorem upper_verma_to_wall : Nonempty ((F).obj (Vhi) ≅ wallVerma) := by
  apply retained_wall m up (hiWt) (high_character m up)
  obtain ⟨j,hj⟩ := bottom_in_string (m+1)
  refine ⟨j,?_⟩
  rw [hj,← neg_sub (hiWt),plus_shift]
  apply weight_ext
  rw [LinearMap.neg_apply,diagonalWeight_h,diagonalWeight_h]

theorem lower_verma_to_wall : Nonempty ((F).obj (Vlo) ≅ wallVerma) := by
  apply retained_wall m up (loWt) (low_character m up)
  obtain ⟨j,hj⟩ := top_in_string (m+1)
  refine ⟨j,?_⟩
  rw [hj,← neg_sub (loWt),minus_shift]
  apply weight_ext
  rw [LinearMap.neg_apply,diagonalWeight_h,diagonalWeight_h,neg_neg]

theorem lower_simple_to_wall : Nonempty ((F).obj (Slo) ≅ wallSimple) := by
  obtain ⟨e⟩ := lower_iso m up
  obtain ⟨v⟩ := lower_verma_to_wall m up
  obtain ⟨a⟩ := wall_iso
  exact ⟨(F).mapIso e.symm ≪≫ v ≪≫ a⟩

end BGG.Sl2.Translation
