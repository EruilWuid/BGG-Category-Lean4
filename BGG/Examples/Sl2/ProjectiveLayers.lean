import BGG.Examples.Sl2.ProjectiveCasimir
import BGG.Examples.Sl2.RegularBlock
import BGG.CategoryO.RestrictedDualCenter
import BGG.CategoryO.LoewySocleSeries

/-! Identifying the layers of P(-m-2) by the kernel and image of the Casimir defect. -/
set_option Elab.async false
noncomputable section
namespace BGG.Sl2
open Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "H" => diagonalSubalgebra
set_option maxHeartbeats 1150000
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
local notation "R" => rootSystem H
local notation "Δ" => standardBase
local notation "U" => Verma.U
local notation "w" => diagonalWeight
open BGG.Weight
local notation "dot" => Center.dotAction H Δ
local notation "s₁" => weylSimple H Δ simpleIndex
local notation "cc" => Center.centralCharacter H Δ
open CategoryTheory BGG.ProjectiveClassification
open scoped ModuleCat.Algebra
local notation "VM" => CategoryO.vermaObject H Δ
local notation "S" => NativeVermaExtensions.simpleObj H Δ
local notation "Pr" => ProjectiveClassification.P H Δ
local notation "DV" => HighestWeightDuality.dualVermaObj H Δ
  (Chevalley.rootAntiInvolution H Δ) (Chevalley.rootAntiInvolution_cartan H Δ)
variable (m : ℕ)
local notation "hiWt" => w (m : ℂ)
local notation "loWt" => w (-(m : ℂ)-2)
set_option backward.isDefEq.respectTransparency false
open BGG.AntidominantEndomorphism
local notation "Q" => Pr (loWt)
local notation "c₀" => eigenvalue (m : ℂ)
local notation "d₀" => casimirDefect m
local notation "π₀" => FiniteLengthProjectiveCover.Cover.q (simpleCover H Δ (loWt))

theorem casimir_dual_verma (z : ℂ) (v : (DV (w z)).obj) :
    casimir • v = eigenvalue z • v := by
  rw [← centralCharacter_casimir]
  exact CategoryODuality.dualVerma_central_scalar H Δ (w z) centralCasimir v

theorem casimir_kernel : (d₀).ker = (π₀).hom.hom.ker := by
  obtain ⟨i,hi,he⟩ := (regular_pair m).radical H Δ
  let : IsSimpleModule U (S (loWt)).obj := BGG.Verma.simpleQuotient_isSimple H Δ (loWt)
  apply le_antisymm
  · exact (simpleCover H Δ (loWt)).proper_le_kernel H Δ _
      (mt LinearMap.ker_eq_top.mp (casimirDefect_ne m))
  · rw [he]
    rintro _ ⟨y,rfl⟩
    let a : BGG.Verma.Space H Δ (hiWt) →ₗ[U] (Q).obj := i.hom.hom
    change casimir • a y - c₀ • a y = 0
    rw [← map_smul,casimir_verma]
    exact sub_eq_zero.mpr ((a.restrictScalars ℂ).map_smul _ _)

theorem casimir_range_lt : (d₀).range < (d₀).ker := by
  obtain ⟨d⟩ := regular_diagram m
  have hk : d.right.hom.hom.ker = (π₀).hom.hom.ker := by
    let : IsSimpleModule U (S (loWt)).obj := BGG.Verma.simpleQuotient_isSimple H Δ (loWt)
    have hco := isSimpleModule_iff_isCoatom.mp
      (IsSimpleModule.congr (d.right.hom.hom.quotKerEquivOfSurjective d.surj_right))
    exact ((simpleCover H Δ (loWt)).unique_maximal H Δ).unique hco
      ((simpleCover H Δ (loWt)).kernel_isCoatom H Δ)
  rw [casimir_kernel,← hk,d.exact]
  apply lt_of_le_of_lt _ d.drop_lt
  rintro _ ⟨x,rfl⟩
  let p := d.drop.hom.hom
  change p (casimir • x - c₀ • x) = 0
  rw [map_sub,map_smul,casimir_dual_verma]
  exact sub_eq_zero.mpr ((p.restrictScalars ℂ).map_smul _ _).symm

theorem casimir_range_equiv : Nonempty ((d₀).range ≃ₗ[U] (S (loWt)).obj) := by
  let a := (d₀).quotKerEquivRange
  let b := (π₀).hom.hom.quotKerEquivOfSurjective (simpleCover H Δ (loWt)).surjective
  exact ⟨a.symm.trans ((Submodule.quotEquivOfEq _ _ (casimir_kernel m)).trans b)⟩

theorem casimir_range_atom : IsAtom (d₀).range := by
  obtain ⟨a⟩ := casimir_range_equiv m
  let : IsSimpleModule U (S (loWt)).obj := BGG.Verma.simpleQuotient_isSimple H Δ (loWt)
  exact isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr a)

theorem projective_submodules (N : Submodule U (Q).obj) :
    N = ⊥ ∨ N = (d₀).range ∨ N = (d₀).ker ∨ N = ⊤ := by
  by_cases ht : N = ⊤
  · exact Or.inr (Or.inr (Or.inr ht))
  by_cases hb : N = ⊥
  · exact Or.inl hb
  let : IsSimpleModule U (S (loWt)).obj := BGG.Verma.simpleQuotient_isSimple H Δ (loWt)
  have hn : N ≤ (d₀).ker := by
    rw [casimir_kernel]
    exact (simpleCover H Δ (loWt)).proper_le_kernel H Δ N ht
  rcases hn.eq_or_lt with he|he
  · exact Or.inr (Or.inr (Or.inl he))
  obtain ⟨i,_,hi⟩ := (regular_pair m).radical H Δ
  have hr := casimir_range_lt m
  rw [casimir_kernel,hi] at hr he
  have hu := TwoWeight.unique_middle i.hom.hom _ (upper_radical_atom m)
    (BGG.Verma.proper_le_maximalSubmodule H Δ (hiWt))
  exact Or.inr (Or.inl ((hu N hb he).trans (hu _ (casimir_range_atom m).ne_bot hr).symm))

theorem projective_socle : LoewySocleSeries.socle U (Q).obj = (d₀).range := by
  refine le_antisymm ?_ (LoewySocleSeries.simple_le_socle
    (isSimpleModule_iff_isAtom.mpr (casimir_range_atom m)))
  apply iSup₂_le
  intro N hN
  have hn : IsAtom N := isSimpleModule_iff_isAtom.mp hN
  have hu := hn.le_iff_eq (casimir_range_atom m).ne_bot
  rcases projective_submodules m N with h|h|h|h
  · exact (hn.ne_bot h).elim
  · exact h.le
  · exact (hu.mp ((casimir_range_lt m).le.trans h.ge)).ge
  · exact (hu.mp (le_top.trans h.ge)).ge

theorem projective_radical : Module.jacobson U (Q).obj = (d₀).ker := by
  rw [casimir_kernel]
  let : IsSimpleModule U (S (loWt)).obj := BGG.Verma.simpleQuotient_isSimple H Δ (loWt)
  let C := simpleCover H Δ (loWt)
  exact le_antisymm (sInf_le (C.kernel_isCoatom H Δ)) (le_sInf fun N hN =>
    le_of_eq ((C.unique_maximal H Δ).unique (C.kernel_isCoatom H Δ) hN))

end BGG.Sl2
