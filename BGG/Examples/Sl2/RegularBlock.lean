import BGG.Examples.Sl2.Indecomposables
import BGG.CategoryO.ReversedVermaExt
import BGG.CategoryO.TwoWeightDistinct

/-! All five isomorphism classes in §3.12 are attained. Also the exercise after §3.3(d). -/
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

attribute [local instance] StandardFiltrationCriterion.criterion_noetherian
  StandardFiltrationCriterion.criterion_enoughProjectives StandardFiltrationCriterion.criterion_hasExt

/-- The five alternatives are pairwise nonisomorphic as objects of O. -/
theorem regular_distinct :
    TwoWeight.DistinctFive (S (hiWt)) (S (loWt)) (VM (hiWt)) (DV (hiWt)) (Pr (loWt)) := by
  let : IsSimpleModule U (S (hiWt)).obj := BGG.Verma.simpleQuotient_isSimple H Δ (hiWt)
  let : IsSimpleModule U (S (loWt)).obj := BGG.Verma.simpleQuotient_isSimple H Δ (loWt)
  let : Nontrivial (S (hiWt)).obj := IsSimpleModule.nontrivial U _
  let : Nontrivial (S (loWt)).obj := IsSimpleModule.nontrivial U _
  let : Nontrivial (VM (hiWt)).obj := (BGG.Verma.indecomposable H Δ (hiWt)).1
  obtain ⟨d⟩ := regular_diagram m
  apply d.distinct (P_indecomposable H Δ (loWt))
  rintro ⟨a⟩
  exact linked_ne m ((BGG.Verma.simpleQuotient_equiv_iff H Δ (loWt) (hiWt)).mp
    ⟨((categoryOInclusion ℂ Algebra H (nPos H Δ)).mapIso a.symm).toLinearEquiv⟩)

def InRegularBlock (X : CategoryO.{0,0,0} ℂ Algebra H (nPos H Δ)) : Prop :=
  CategoryO.HasGeneralizedCentralCharacter (cc (hiWt)) X.obj ∧ ModuleIndecomposable U X.obj

private theorem simple_indecomposable (z : ℂ) : ModuleIndecomposable U (S (w z)).obj := by
  let : Nontrivial (S (w z)).obj :=
    (BGG.Verma.simpleQuotient_isSimple H Δ (w z)).nontrivial
  exact BGG.Verma.quotient_indecomposable H Δ (w z) (BGG.Verma.maximalSubmodule H Δ (w z)).mkQ
    (BGG.Verma.maximalSubmodule H Δ (w z)).mkQ_surjective

theorem regular_members :
    InRegularBlock m (S (hiWt)) ∧ InRegularBlock m (S (loWt)) ∧
    InRegularBlock m (VM (hiWt)) ∧ InRegularBlock m (DV (hiWt)) ∧ InRegularBlock m (Pr (loWt)) := by
  have he : cc (hiWt) = cc (loWt) := ((regular_pair m).fiber _).mpr (.inr rfl)
  have hb : CategoryO.HasGeneralizedCentralCharacter (cc (hiWt)) (Pr (loWt)).obj :=
    he.symm ▸ P_hasGeneralizedCentralCharacter H Δ (loWt)
  have ht : CategoryO.HasGeneralizedCentralCharacter (cc (hiWt)) (S (loWt)).obj := by
    rw [he]
    exact (CategoryO.simple_centralBlockProperty H Δ (loWt)).2
  obtain ⟨d⟩ := regular_diagram m
  let : Nontrivial (S (loWt)).obj := (simple_indecomposable (-(m:ℂ)-2)).1
  exact ⟨⟨(CategoryO.simple_centralBlockProperty H Δ (hiWt)).2,simple_indecomposable m⟩,
    ⟨ht,simple_indecomposable _⟩,
    ⟨(CategoryO.verma_centralBlockProperty H Δ (hiWt)).2,BGG.Verma.indecomposable H Δ (hiWt)⟩,
    ⟨CategoryO.HasGeneralizedCentralCharacter.of_surjective _ d.drop.hom.hom d.surj_drop hb,
      d.dual_structure.1⟩,⟨hb,P_indecomposable H Δ (loWt)⟩⟩

/-- Reversing the two arguments in §3.3(d) gives a nonzero Ext group for every m. -/
theorem reversed_verma_ext :
    Nontrivial (CategoryTheory.Abelian.Ext (DV (loWt)) (VM (hiWt)) 1) :=
  (regular_pair m).reversed_ext H Δ

open CategoryTheory.Abelian

/-- The additional Ext vanishing used in the book's proof of §3.12. -/
theorem upper_simple_ext_verma :
    Subsingleton (Ext (S (hiWt)) (VM (hiWt)) 1) := by
  obtain ⟨d⟩ := regular_diagram m
  have hex : Function.Exact d.inc.hom.hom d.right.hom.hom := by
    intro x
    change x ∈ d.right.hom.hom.ker ↔ x ∈ d.inc.hom.hom.range
    rw [d.exact]
  let T := ShortComplex.mk d.inc d.right (by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (hex _).mpr ⟨x,rfl⟩)
  have ht : T.ShortExact := by
    apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
      (categoryOInclusion ℂ Algebra H (nPos H Δ))
    exact ModuleCat.shortComplex_shortExact _ hex d.mono_inc d.surj_right
  let : Injective T.X₂ := d.big_injective
  let : Subsingleton (Ext (S (hiWt)) T.X₂ 1) := Ext.subsingleton_of_injective _ _ 0
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨z,hz⟩ := Ext.covariant_sequence_exact₁ (S (hiWt)) ht x (Subsingleton.elim _ _) rfl
  obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  have hg : g = 0 := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact BGG.Verma.simple_hom_eq_zero_of_ne H Δ (hiWt) (loWt) (linked_ne m).symm g.hom.hom
  rw [hg,Ext.mk₀_zero,Ext.zero_comp] at hz
  exact hz.symm

end BGG.Sl2
