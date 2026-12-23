import BGG.Examples.Sl2.TranslationToWall
import BGG.Examples.Sl2.TwoRetainedWeights

/-! The actual rank one counterexample in Exercise §7.2 and the
wall-crossing values on both Verma modules and the lower simple. -/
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


theorem wall_back_cover : Nonempty ((R).obj wallVerma ≅ Pr) := by
  apply two_weights_projective m (ω) (source m up) (back_integral m up) _
    (from_wall_representative m up) (ω) rfl wall_projective (low_character m up)
  · rw [plus_shift]
    exact top_in_string (m+1)
  · rw [minus_shift]
    exact bottom_in_string (m+1)

theorem crossing_upperVerma : Nonempty ((Θ).obj (Vhi) ≅ Pr) := by
  obtain ⟨e⟩ := upper_verma_to_wall m up
  obtain ⟨a⟩ := wall_back_cover m up
  exact ⟨(R).mapIso e ≪≫ a⟩

theorem crossing_lowerVerma : Nonempty ((Θ).obj (Vlo) ≅ Pr) := by
  obtain ⟨e⟩ := lower_verma_to_wall m up
  obtain ⟨a⟩ := wall_back_cover m up
  exact ⟨(R).mapIso e ≪≫ a⟩

theorem crossing_lowerSimple : Nonempty ((Θ).obj (Slo) ≅ Pr) := by
  obtain ⟨e⟩ := lower_iso m up
  obtain ⟨a⟩ := crossing_lowerVerma m up
  exact ⟨(Θ).mapIso e.symm ≪≫ a⟩

theorem opposite_cover :
    Nonempty ((T (hiWt) (loWt) (opposite_integral m)).obj
      (blockVerma H Δ (cc (hiWt)) (hiWt) rfl) ≅
        centralProjective H Δ (cc (loWt)) (loWt) rfl) := by
  apply two_weights_projective m (hiWt) (loWt) (opposite_integral m) _
    (opposite_representative m) (hiWt) rfl _ rfl
  · rw [sub_self]
    exact zero_in_even_string (m+1)
  · obtain ⟨j,hj⟩ := bottom_in_string (2*(m+1))
    refine ⟨j,?_⟩
    rw [hj]
    apply weight_ext
    rw [LinearMap.sub_apply,diagonalWeight_h,diagonalWeight_h,diagonalWeight_h]
    push_cast
    ring
  · exact centralCategory_projective_of_projective H Δ _ _ (verma_projective_nat m)

theorem opposite_not_verma (ν : Wt) :
    ¬ Nonempty (((T (hiWt) (loWt) (opposite_integral m)).obj
      (blockVerma H Δ (cc (hiWt)) (hiWt) rfl)).obj ≃ₗ[U] V ν) := by
  rintro ⟨e⟩
  obtain ⟨a⟩ := opposite_cover m
  exact lower_cover_not_verma m ν
    ⟨((centralCategoryInclusion H Δ (cc (loWt))).mapIso a).toLinearEquiv.symm.trans e⟩

theorem one_to_minus_three :
    ∃ h : Center.IntegralWeight H Δ (w (-3) - w 1), ∀ ν : Wt,
    ¬ Nonempty (((T (w 1) (w (-3)) h).obj (blockVerma H Δ (cc (w 1)) (w 1) rfl)).obj ≃ₗ[U] V ν) := by
  have he : (-3:ℂ) = -((1:ℕ):ℂ)-2 := by norm_num
  rw [he,show (1:ℂ) = ((1:ℕ):ℂ) by norm_num]
  exact ⟨opposite_integral 1,opposite_not_verma 1⟩

end BGG.Sl2.Translation
