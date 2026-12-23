import BGG.Examples.Sl2.TranslationKillsUpper
import BGG.Examples.Sl2.CrossingImages
import BGG.CategoryO.CentralCokernel

/-! Exercise §7.15. Compute the actual cokernels of the adjunction units
in the rank one regular integral blocks. -/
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
local notation "ι" => centralCategoryToO H Δ (cc (source m up))
local notation "DV" => HighestWeightDuality.dualVermaObj H Δ
  (Chevalley.rootAntiInvolution H Δ) (Chevalley.rootAntiInvolution_cartan H Δ) (hiWt)


theorem cover_nonzero : ¬ IsZero (Pr) := by
  intro hz
  let : Nontrivial (Pr).obj := (ProjectiveClassification.P_indecomposable H Δ (loWt)).1
  obtain ⟨z,hz₀⟩ := exists_ne (0 : (Pr).obj)
  have he := congrArg (fun f => f.hom.hom) ((IsZero.iff_id_eq_zero _).mp hz)
  exact hz₀ (DFunLike.congr_fun he z)

theorem transported_unit_ne {X : regular m up} (e : (Θ).obj X ≅ Pr) :
    ((adj m up).unit.app X ≫ e.hom).hom.hom ≠ 0 := by
  intro he
  have hz : (adj m up).unit.app X = 0 := by
    apply (cancel_mono e.hom).mp
    rw [zero_comp]
    apply ObjectProperty.hom_ext
    exact ModuleCat.hom_ext he
  have hf := (Shuffling.unit_zero_iff (adj m up) X).mp hz
  exact cover_nonzero m up (IsZero.of_iso ((R).map_isZero hf) e.symm)

theorem shuffle_upperVerma : Nonempty ((Sh).obj (Vhi) ≅ Slo) := by
  obtain ⟨e⟩ := crossing_upperVerma m up
  obtain ⟨d⟩ := regular_diagram m
  let f := (adj m up).unit.app (Vhi)
  have he := upper_range m d (f ≫ e.hom).hom.hom (transported_unit_ne m up e)
  let a := CentralCokernel.afterIso H Δ (cc (source m up)) f e d.right.hom.hom d.surj_right he
  exact ⟨ObjectProperty.isoMk _ a.toModuleIso⟩

theorem shuffle_of_simple_image (X : regular m up) [IsSimpleModule U X.obj]
    (e : (Θ).obj X ≅ Pr) : Nonempty ((ι).obj ((Sh).obj X) ≅ DV) := by
  obtain ⟨d⟩ := regular_diagram m
  let f := (adj m up).unit.app X
  have he := lower_range m d (M:=X.obj) (f ≫ e.hom).hom.hom (transported_unit_ne m up e)
  let a := CentralCokernel.afterIso H Δ (cc (source m up)) f e d.drop.hom.hom d.surj_drop he
  exact ⟨ObjectProperty.isoMk _ a.toModuleIso⟩

theorem shuffle_lowerVerma : Nonempty ((ι).obj ((Sh).obj (Vlo)) ≅ DV) := by
  let : IsSimpleModule U (Vlo).obj := lower_simple m
  obtain ⟨e⟩ := crossing_lowerVerma m up
  exact shuffle_of_simple_image m up (Vlo) e

theorem shuffle_lowerSimple : Nonempty ((ι).obj ((Sh).obj (Slo)) ≅ DV) := by
  let : IsSimpleModule U (Slo).obj := BGG.Verma.simpleQuotient_isSimple H Δ (loWt)
  obtain ⟨e⟩ := crossing_lowerSimple m up
  exact shuffle_of_simple_image m up (Slo) e

/-- The whole table uses the very same wall-crossing and cokernel functors. -/
theorem wall_and_shuffle :
    Nonempty ((Θ).obj (Vhi) ≅ Pr) ∧ Nonempty ((Θ).obj (Vlo) ≅ Pr) ∧
    IsZero ((Θ).obj (Shi)) ∧ Nonempty ((Θ).obj (Slo) ≅ Pr) ∧
    Nonempty ((Sh).obj (Vhi) ≅ Slo) ∧ Nonempty ((ι).obj ((Sh).obj (Vlo)) ≅ DV) ∧
    IsZero ((Sh).obj (Shi)) ∧ Nonempty ((ι).obj ((Sh).obj (Slo)) ≅ DV) :=
  ⟨crossing_upperVerma m up,crossing_lowerVerma m up,crossing_upperSimple m up,
    crossing_lowerSimple m up,shuffle_upperVerma m up,shuffle_lowerVerma m up,
    shuffle_upperSimple m up,shuffle_lowerSimple m up⟩

end BGG.Sl2.Translation
