import BGG.Examples.Sl2.TranslationWeights
import BGG.CategoryO.TranslationShuffling

/-! Both integral weights in a regular sl₂ block translate into the same
singular block. Work with both choices of source for §§7.7 and 7.15. -/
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


def source : Wt := if up then hiWt else loWt

theorem high_character : cc (hiWt) = cc (source m up) := by
  cases up
  · exact same_block m
  · rfl

theorem low_character : cc (loWt) = cc (source m up) := (same_block m).symm.trans (high_character m up)

theorem source_integral : Center.IntegralWeight H Δ (ω-source m up) := by
  cases up
  · exact forward_integral m
  · intro i
    refine ⟨-(m:ℤ)-1,?_⟩
    change (ω-hiWt) ((generatorBasis H Δ).h' i) = _
    rw [h_simple,LinearMap.sub_apply,diagonalWeight_h,diagonalWeight_h]
    push_cast
    ring

theorem back_integral : Center.IntegralWeight H Δ (source m up-ω) :=
  TranslationAdjunction.reverseCompatible H Δ (source m up) (ω) (source_integral m up)

theorem to_wall_representative :
    representative H Δ (source m up) (ω) (source_integral m up) = w ((m+1:ℕ):ℂ) := by
  cases up
  · exact forward_representative m
  · apply representative_of_sign
    right
    apply weight_ext
    simp only [source,ite_true,LinearMap.sub_apply,diagonalWeight_h,Nat.cast_add,Nat.cast_one]
    ring

theorem from_wall_representative :
    representative H Δ (ω) (source m up) (back_integral m up) = w ((m+1:ℕ):ℂ) := by
  cases up
  · exact reverse_representative m
  · apply representative_of_sign
    left
    apply weight_ext
    simp only [source,ite_true,LinearMap.sub_apply,diagonalWeight_h,Nat.cast_add,Nat.cast_one]
    ring

abbrev regular := C (cc (source m up))
abbrev singular := C (cc (ω))

def upperVerma : regular m up :=
  blockVerma H Δ _ (hiWt) (high_character m up)

def lowerVerma : regular m up :=
  blockVerma H Δ _ (loWt) (low_character m up)

def upperSimple : regular m up :=
  centralSimple H Δ _ (hiWt) (high_character m up)

def lowerSimple : regular m up :=
  centralSimple H Δ _ (loWt) (low_character m up)

def largeCover : regular m up :=
  centralProjective H Δ _ (loWt) (low_character m up)

def wallVerma : singular := blockVerma H Δ _ (ω) rfl
def wallSimple : singular := centralSimple H Δ _ (ω) rfl

abbrev intoWall : regular m up ⥤ singular := T (source m up) (ω) (source_integral m up)
abbrev outOfWall : singular ⥤ regular m up := T (ω) (source m up) (back_integral m up)

abbrev crossing : regular m up ⥤ regular m up := intoWall m up ⋙ outOfWall m up

abbrev shuffling : regular m up ⥤ regular m up :=
  TranslationShuffling.shuffle H Δ (source m up) (ω) (source_integral m up)

abbrev adj : intoWall m up ⊣ outOfWall m up :=
  TranslationAdjunction.adjunction H Δ _ _ (source_integral m up) (back_integral m up)

theorem lower_iso : Nonempty (lowerVerma m up ≅ lowerSimple m up) := by
  obtain ⟨a⟩ := (regular_pair m).lower_iso H Δ
  exact ⟨ObjectProperty.isoMk _ ((categoryOInclusion ℂ Algebra H (nPos H Δ)).mapIso a)⟩

theorem wall_not_nat (n : ℕ) : (-1:ℂ) ≠ (n:ℂ) := by
  intro he
  have hh := congrArg Complex.re he
  norm_num at hh
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem wall_iso : Nonempty (wallVerma ≅ wallSimple) := by
  let := BGG.Sl2.Verma.delta_isSimple_of_not_nat (-1) wall_not_nat
  let : IsSimpleModule U (V (ω)) := IsSimpleModule.congr (vermaComparison (-1))
  let q := (BGG.Verma.maximalSubmodule H Δ (ω)).mkQ
  have hn : q ≠ 0 := fun he =>
    BGG.Verma.simpleGenerator_ne_zero H Δ (ω) (LinearMap.congr_fun he (BGG.Verma.generator H Δ (ω)))
  exact ⟨ObjectProperty.isoMk _ (LinearEquiv.ofBijective q
    ⟨LinearMap.injective_of_ne_zero hn,(BGG.Verma.maximalSubmodule H Δ (ω)).mkQ_surjective⟩).toModuleIso⟩

theorem wall_projective : Projective wallVerma := by
  apply centralCategory_projective_of_projective H Δ
  apply (CategoryO.verma_projective_iff_shiftedDominant H Δ (ω)).mpr
  exact shifted_dominant_of_no_reflected_nat (-1) (by rw [show -(-1:ℂ)-2 = -1 by norm_num];exact wall_not_nat)

end BGG.Sl2.Translation
