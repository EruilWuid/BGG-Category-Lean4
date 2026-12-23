import BGG.Examples.Sl2.TranslationWeights
import BGG.CategoryO.SimpleExtHom

/-! Ranges of nonzero maps into the large projective in rank one. -/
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
local notation "Q" => ProjectiveClassification.P H Δ (loWt)
local notation "DV" => HighestWeightDuality.dualVermaObj H Δ
  (Chevalley.rootAntiInvolution H Δ) (Chevalley.rootAntiInvolution_cartan H Δ) (hiWt)
local notation "A" => CategoryO.vermaObject H Δ (hiWt)
local notation "B" => NativeVermaExtensions.simpleObj H Δ (loWt)
local notation "D" => TwoWeight.Diagram (NativeVermaExtensions.simpleObj H Δ (hiWt)) (B) (A) (Q) (DV)


theorem upper_end_surj (f : V (hiWt) →ₗ[U] V (hiWt)) (hf : f ≠ 0) :
    Function.Surjective f := by
  obtain ⟨c,hc,_⟩ := BGG.Verma.endomorphism_eq_scalar H Δ (hiWt) f
  have hne : c ≠ 0 := by
    intro hz
    apply hf
    rw [hc,hz,zero_smul]
  intro x
  refine ⟨c⁻¹ • x,?_⟩
  rw [hc]
  exact smul_inv_smul₀ hne x

theorem upper_range (d : D) (f : V (hiWt) →ₗ[U] (Q).obj) (hf : f ≠ 0) :
    f.range = d.right.hom.hom.ker := by
  let i := d.inc.hom.hom
  have hk : d.right.hom.hom.comp f = 0 :=
    BGG.Verma.hom_simple_eq_zero_of_ne H Δ (hiWt) (loWt) (linked_ne m).symm _
  have hle : f.range ≤ i.range := by
    rw [show i.range = _ from d.exact.symm]
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun hk x
  let e := LinearEquiv.ofInjective i d.mono_inc
  let q := e.symm.toLinearMap.comp (f.codRestrict i.range (fun x => hle ⟨x,rfl⟩))
  have he (x : V (hiWt)) : i (q x) = f x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨f x,hle ⟨x,rfl⟩⟩)
  have hq : q ≠ 0 := by
    intro hz
    apply hf
    apply LinearMap.ext
    intro x
    rw [← he,hz,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  have hs : Function.Surjective q := upper_end_surj m q hq
  rw [d.exact]
  refine le_antisymm hle ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,rfl⟩ := hs x
  exact ⟨z,(he z).symm⟩

theorem lower_range (d : D) {M : Type} [AddCommGroup M] [Module U M] [IsSimpleModule U M]
    (f : M →ₗ[U] (Q).obj) (hf : f ≠ 0) :
    f.range = d.drop.hom.hom.ker := by
  let : Nontrivial (B).obj := (BGG.Verma.simpleQuotient_isSimple H Δ (loWt)).nontrivial
  have ha : IsAtom f.range :=
    isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr
      (LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf)).symm)
  have hle : f.range ≤ d.inc.hom.hom.range := by
    apply d.max_right
    intro he
    exact d.inc_proper ((ha.le_iff_eq (ne_bot_of_gt d.drop_lt)).mp
      (show d.inc.hom.hom.range ≤ f.range by rw [he]; exact le_top) |>.trans he)
  have hlt : f.range < d.inc.hom.hom.range := by
    apply lt_of_le_of_ne hle
    intro he
    rw [he] at ha
    exact d.drop_lt.ne ((ha.le_iff_eq d.drop_ker).mp d.drop_lt.le)
  have hu := TwoWeight.unique_middle d.inc.hom.hom _ d.atom d.max_left
  exact (hu f.range ha.ne_bot hlt).trans (hu _ d.drop_ker d.drop_lt).symm

end BGG.Sl2.Translation
