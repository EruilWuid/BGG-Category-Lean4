import BGG.Examples.Sl2.TranslationFlags

/-! A projective translated from a Verma with two retained string weights
is the lower projective cover. This applies both within the regular block
and on the way out of the singular block. -/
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

open BGG.ProjectiveClassification

theorem two_weights_multiplicity (x y : Wt) (h : Center.IntegralWeight H Δ (y-x))
    (k : ℕ) (hk : representative H Δ x y h = w k) (η : Wt) (hη : cc η = cc x)
    (hb : cc (loWt) = cc y)
    (ha : ∃ j, stringWeight k j = hiWt - η) (hd : ∃ j, stringWeight k j = loWt - η) :
    vermaMultiplicity H Δ ((T x y h).obj (blockVerma H Δ (cc x) η hη)).property.1 =
      Finsupp.single (hiWt) 1 + Finsupp.single (loWt) 1 := by
  ext ν
  rw [translated_multiplicity x y h k hk]
  have he : cc ν = cc y ↔ ν = hiWt ∨ ν = loWt := by
    rw [← hb,← same_block m,central_fiber]
  rw [he]
  by_cases hx : ν = hiWt
  · subst ν
    simp [ha,linked_ne m]
  by_cases hy : ν = loWt
  · subst ν
    simp [hd,linked_ne m]
  simp [hx,hy]

theorem two_weights_projective (x y : Wt) (h : Center.IntegralWeight H Δ (y-x))
    (k : ℕ) (hk : representative H Δ x y h = w k) (η : Wt) (hη : cc η = cc x)
    (hp : Projective (blockVerma H Δ (cc x) η hη)) (hb : cc (loWt) = cc y)
    (ha : ∃ j, stringWeight k j = hiWt - η) (hd : ∃ j, stringWeight k j = loWt - η) :
    Nonempty ((T x y h).obj (blockVerma H Δ (cc x) η hη) ≅
      centralProjective H Δ (cc y) (loWt) hb) := by
  let A := (T x y h).obj (blockVerma H Δ (cc x) η hη)
  let X := (J (cc y)).obj A
  have hp' : Projective A := TranslationHomological.translation_projective H Δ x y h _ hp
  let : (projection H Δ (cc y)).IsLeftAdjoint :=
    (CentralProjectionHom.projectionLeft H Δ (cc y)).isLeftAdjoint
  let : Projective X := (CentralProjectionHom.projectionRight H Δ (cc y)).map_projective A hp'
  have hm : vermaMultiplicity H Δ X.property =
      Finsupp.single (hiWt) 1 + Finsupp.single (loWt) 1 :=
    two_weights_multiplicity m x y h k hk η hη hb ha hd
  obtain ⟨a⟩ := projective_equiv_of_two_standard_terms H Δ X _ _ (linked_ne m).symm
    (upper_projective_terms m) (lower_projective_terms m) hm
  exact ⟨ObjectProperty.isoMk _ a.toModuleIso⟩

theorem lower_cover_not_verma (ν : Wt) :
    ¬ Nonempty ((P H Δ (loWt)).obj ≃ₗ[U] V ν) := by
  rintro ⟨e⟩
  let F : VermaFiltration (M:=(P H Δ (loWt)).obj) H Δ := StandardFiltration.single ν e
  have h : vermaMultiplicity H Δ (P H Δ (loWt)).property = Finsupp.single ν 1 := by
    rw [F.vermaMultiplicity_eq_vector H Δ _]
    change (∑ _ : Fin 1, Finsupp.single ν (1:ℤ)) = _
    simp
  rw [lower_projective_terms] at h
  have hh := DFunLike.congr_fun h (hiWt)
  have hl := DFunLike.congr_fun h (loWt)
  by_cases hn : ν = hiWt
  · subst ν
    simp [linked_ne m] at hl
  · simp [linked_ne m,hn] at hh

end BGG.Sl2.Translation
