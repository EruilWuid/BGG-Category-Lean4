import BGG.Examples.Sl2.Indecomposables
import BGG.Examples.Sl2.CasimirSplitting
import BGG.CategoryO.DualNumberAlgebra
import BGG.CategoryO.AntidominantEndomorphism

/-! Casimir action and the actual endomorphism algebra of the lower projective in §3.12. -/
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

/-- The nilpotent part of the Casimir acting on the lower projective. -/
def casimirDefect : Module.End U (Q).obj where
  toFun x := casimir • x - c₀ • x
  map_add' x y := by rw [smul_add,smul_add]; abel
  map_smul' a x := by
    change casimir • (a • x) - c₀ • (a • x) = a • (casimir • x - c₀ • x)
    rw [smul_sub,smul_comm a (c₀),← mul_smul,← mul_smul,
      Subalgebra.mem_center_iff.mp casimir_central a]

theorem casimirDefect_ne : casimirDefect m ≠ 0 := by
  intro hz
  obtain ⟨i,p,hi,hp,he,hn⟩ := (regular_pair m).cover_sequence H Δ
  have hc (x : (Q).obj) : casimir • x = eigenvalue (-(m:ℂ)-2) • x := by
    rw [eigenvalue_reflected]
    exact sub_eq_zero.mp (LinearMap.congr_fun hz x)
  obtain ⟨s,hs⟩ := split_of_scalar_casimir (Q) m (-(m:ℂ)-2) i p hi hp he hc
  exact hn (retract_of_section i p hi he s hs)

theorem casimirDefect_square : casimirDefect m * casimirDefect m = 0 := by
  obtain ⟨i,p,_,_,he,_⟩ := (regular_pair m).cover_sequence H Δ
  apply LinearMap.ext
  intro x
  have hz : p (casimirDefect m x) = 0 := by
    change p (casimir • x - c₀ • x) = 0
    rw [map_sub,map_smul,casimir_verma,eigenvalue_reflected]
    exact sub_eq_zero.mpr ((p.restrictScalars ℂ).map_smul _ _).symm
  obtain ⟨y,hy⟩ := (he _).mp hz
  change casimirDefect m (casimirDefect m x) = 0
  rw [← hy]
  change casimir • i y - c₀ • i y = 0
  rw [← map_smul,casimir_verma]
  exact sub_eq_zero.mpr ((i.restrictScalars ℂ).map_smul _ _)

theorem regular_fiber_card : Nat.card (CentralOrbit H Δ (loWt)) = 2 := by
  let a : CentralOrbit H Δ (loWt) := ⟨loWt,rfl⟩
  let b : CentralOrbit H Δ (loWt) := ⟨hiWt,((regular_pair m).fiber _).mpr (.inr rfl)⟩
  refine Nat.card_eq_two_iff.mpr ⟨a,b,fun he => linked_ne m (congrArg Subtype.val he),?_⟩
  ext z
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_univ,iff_true]
  exact (((regular_pair m).fiber z.val).mp z.property).imp (fun h => Subtype.ext h)
    (fun h => Subtype.ext h)

theorem projective_end_dim : finrank ℂ ((Q) ⟶ (Q)) = 2 :=
  (finrank_end_eq_card_orbit H Δ (loWt) (lower_integral m)
    ((regular_pair m).no_wall H Δ)).trans (regular_fiber_card m)

def casimirEnd : CategoryTheory.End (Q) :=
  ObjectProperty.homMk (ModuleCat.ofHom (casimirDefect m))

theorem casimirEnd_ne : casimirEnd m ≠ 0 := fun he =>
  casimirDefect_ne m (congrArg (fun t : CategoryTheory.End (Q) => t.hom.hom) he)

theorem casimirEnd_square : casimirEnd m * casimirEnd m = 0 := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact casimirDefect_square m

/-- This is an algebra isomorphism with the categorical endomorphism ring. -/
def endomorphismAlgebra : DualNumber ℂ ≃ₐ[ℂ] CategoryTheory.End (Q) :=
  TwoWeight.dualNumberEquiv (projective_end_dim m) (casimirEnd m) (casimirEnd_square m) (casimirEnd_ne m)

theorem endomorphismAlgebra_eps : endomorphismAlgebra m DualNumber.eps = casimirEnd m :=
  TwoWeight.dualNumberEquiv_eps (projective_end_dim m) (casimirEnd m) (casimirEnd_square m) (casimirEnd_ne m)

end BGG.Sl2
