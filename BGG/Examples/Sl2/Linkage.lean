import BGG.Examples.Sl2.RootVerma
import BGG.CategoryO.ProjectiveVermaCriterion
import BGG.Weight.WeylLength

/-! Rank-one dominance, linkage and projectivity with the actual matrix weights. -/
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

theorem h_simple (i : standardBase.support) : (generatorBasis H Δ).h' i = hInDiagonal := by
  rw [simpleIndex_unique i]
  exact (show (generatorBasis H Δ).h' simpleIndex = (R).coroot alpha from
    Subtype.ext (generatorBasis_h H Δ simpleIndex)).trans coroot_alpha

theorem rho_h : Center.rho H Δ hInDiagonal = 1 :=
  (congrArg (Center.rho H Δ) (h_simple simpleIndex).symm).trans (Center.rho_coroot H Δ simpleIndex)

theorem pos_eq_alpha (a : diagonalSubalgebra.root) (ha : standardBase.IsPos a) : a = alpha := by
  rcases root_sign a with h|h
  · exact (R).root.injective h
  · rw [(R).root_eq_neg_iff.mp h,RootPairing.Base.isPos_iff,
      show standardBase.height ((R).reflectionPerm alpha alpha) = -standardBase.height alpha
        from standardBase.height_reflectionPerm_self alpha] at ha
    have hp := standardBase.isPos_of_mem_support simpleIndex.property
    change 0 < standardBase.height alpha at hp
    omega

theorem dominant_nat (m : ℕ) : DominantIntegral H Δ (w m) := by
  intro i
  exact ⟨m,by rw [h_simple,diagonalWeight_h]⟩

theorem shifted_dominant_nat (m : ℕ) : BGG.Verma.ShiftedDominant H Δ (w m) := by
  intro a ha z hz he
  rw [pos_eq_alpha a ha,coroot_alpha,LinearMap.add_apply,diagonalWeight_h,rho_h] at he
  have he' : (m : ℤ) + 1 = z := by exact_mod_cast he
  omega

theorem verma_projective_nat (m : ℕ) :
    CategoryTheory.Projective (CategoryO.vermaObject H Δ (w m)) :=
  (CategoryO.verma_projective_iff_shiftedDominant H Δ (w m)).mpr (shifted_dominant_nat m)

theorem weyl_two (g : (R).weylGroup) : g = 1 ∨ g = s₁ := by
  obtain ⟨a,rfl⟩ := weylWord_surjective H Δ g
  induction a with
  | nil => exact Or.inl rfl
  | cons j a ih =>
    rw [weylWord_cons,simpleIndex_unique j]
    rcases ih with he|he
    · exact Or.inr (by rw [he,mul_one])
    · exact Or.inl (by rw [he,weylSimple_mul_self])

/-- The actual affine reflection in the scalar coordinate of the diagonal line. -/
theorem dot_reflection (z : ℂ) : dot (s₁).val (w z) = w (-z-2) := by
  change dot (RootPairing.Equiv.reflection (R) simpleIndex) (w z) = _
  rw [Center.dotAction_simpleReflection,Center.simpleDotWeight,h_simple,
    generatorBasis_baseSupp,show simpleIndex.val = alpha from rfl,root_alpha,diagonalWeight_h]
  apply weight_ext
  rw [LinearMap.sub_apply,LinearMap.smul_apply,diagonalWeight_h,diagonalWeight_h,diagonalWeight_h,
    smul_eq_mul]
  ring

/-- The entire central fibre, including the fixed point at minus one. -/
theorem central_fiber (z : ℂ) (η : H →ₗ[ℂ] ℂ) :
    cc η = cc (w z) ↔ η = w z ∨ η = w (-z-2) := by
  rw [Center.centralCharacter_eq_iff_weylDotOrbit]
  constructor
  · rintro ⟨g,hg⟩
    rcases weyl_two g with rfl|rfl
    · exact Or.inl (hg.symm.trans (Center.dotAction_one H Δ _))
    · exact Or.inr (hg.symm.trans (dot_reflection z))
  · rintro (rfl|rfl)
    · exact ⟨1,Center.dotAction_one H Δ _⟩
    · exact ⟨s₁,dot_reflection z⟩

end BGG.Sl2
