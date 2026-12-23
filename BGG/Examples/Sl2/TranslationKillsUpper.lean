import BGG.Examples.Sl2.TranslationFromWall

/-! Rank one §§7.7, 7.15. A nonzero simple with zero translation gives
a concrete unit which fails to be a monomorphism. -/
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


theorem cover_to_upper_zero (f : Pr ⟶ Shi) : f = 0 := by
  let a : ProjectiveClassification.P H Δ (loWt) ⟶ NativeVermaExtensions.simpleObj H Δ (hiWt) :=
    ObjectProperty.homMk f.hom
  have ha := ProjectiveHom.P_hom_simple_eq_zero_of_ne H Δ _ _ (linked_ne m) a
  apply ObjectProperty.hom_ext
  exact congrArg (fun u => u.hom) ha

theorem upper_simple_killed : IsZero ((F).obj (Shi)) := by
  let a : (R) ⊣ (F) := TranslationAdjunction.adjunction H Δ _ _
    (back_integral m up) (source_integral m up)
  let e := TranslationReverseVerma.linearAdjointHom (K:=ℂ) a wallVerma (Shi)
  obtain ⟨p⟩ := wall_back_cover m up
  have h : ∀ f : wallVerma ⟶ (F).obj (Shi), f = 0 := by
    intro f
    have hz := cover_to_upper_zero m up (p.inv ≫ e.symm f)
    have hz' : e.symm f = 0 := by
      apply (cancel_epi p.inv).mp
      rw [hz,comp_zero]
    exact e.symm.injective (hz'.trans (map_zero e.symm).symm)
  let : (F).IsLeftAdjoint := (adj m up).isLeftAdjoint
  let q : Vhi ⟶ Shi := ObjectProperty.homMk
    (ModuleCat.ofHom (BGG.Verma.maximalSubmodule H Δ (hiWt)).mkQ)
  let : Epi q := (centralCategory_epi_iff_surjective H Δ _ q).mpr
    (BGG.Verma.maximalSubmodule H Δ (hiWt)).mkQ_surjective
  obtain ⟨v⟩ := upper_verma_to_wall m up
  let b := v.inv ≫ (F).map q
  have hb : Epi b := by unfold b; infer_instance
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi b).mp
  rw [Category.comp_id,comp_zero]
  exact h b

theorem crossing_upperSimple : IsZero ((Θ).obj (Shi)) :=
  (R).map_isZero (upper_simple_killed m up)

theorem shuffle_upperSimple : IsZero ((Sh).obj (Shi)) :=
  Shuffling.vanishes_of_killed (adj m up) (upper_simple_killed m up)

theorem upper_unit_not_mono : ¬ Mono ((adj m up).unit.app (Shi)) := by
  intro hm
  have hz : IsZero (Shi) := IsZero.of_mono ((adj m up).unit.app (Shi)) (crossing_upperSimple m up)
  have he := congrArg (fun f => f.hom.hom) ((IsZero.iff_id_eq_zero _).mp hz)
  exact BGG.Verma.simpleGenerator_ne_zero H Δ (hiWt)
    (DFunLike.congr_fun he (BGG.Verma.simpleGenerator H Δ (hiWt)))

end BGG.Sl2.Translation
