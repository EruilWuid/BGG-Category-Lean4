import BGG.Verma.SimplePBWLeadingWord
import Mathlib.Data.List.Sort

/-! The PBW pivot of a right product is obtained by sorting its concatenation.
Distinct input words give distinct pivot columns even at repeated degrees. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma
open BGG.PBW LieAlgebra
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
attribute [local instance] lieRingModule lieModule
local notation "N" => finrank K (nNeg H Δ)
local notation "I" => Fin (N)
local notation "W" => OrderedWord (N)
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UB" => UniversalEnvelopingAlgebra K (bNeg H Δ)
local notation "P" => MvPolynomial Δ.support K
local notation "G" => generatorBasis H Δ
local notation "b" => negativeRootBasis H Δ
local notation "B" => orderedMonomialBasis (b)
local notation "F" => wordFiltration (b)
local notation "Y" => Center.negativeSimple H Δ
local notation "j₋" => envelopingMap (LieSubalgebra.incl (nNeg H Δ))
local notation "jᵦ" => envelopingMap (LieSubalgebra.incl (bNeg H Δ))

variable (ν α : H →ₗ[K] K) (w : List (Fin (finrank K (nNeg H Δ))))
  (hw : negativeWordWeight H Δ w = -α)

def sortedProduct (v : List (I)) : W :=
  (orderedWordMultiset (N)).symm (v : Multiset (I))

theorem sortedProduct_perm (v : List (I)) : (sortedProduct H Δ v).val.Perm v :=
  Multiset.coe_eq_coe.mp ((orderedWordMultiset (N)).apply_symm_apply (v : Multiset (I)))

def wallPivot (hw : negativeWordWeight H Δ w = -α) (u : WeightWords H Δ (ν+α)) :
    WeightWords H Δ ν := by
  refine ⟨sortedProduct H Δ (u.val.val ++ w),?_⟩
  unfold negativeWordWeight
  rw [((sortedProduct_perm H Δ _).map (negativeRootWeight H Δ)).sum_eq,
      List.map_append,List.sum_append]
  change negativeWordWeight H Δ u.val.val + negativeWordWeight H Δ w = ν
  rw [u.property,hw,add_neg_cancel_right]

include hw in
theorem wallPivot_length (u : WeightWords H Δ (ν+α)) :
    (wallPivot H Δ ν α w hw u).val.val.length = u.val.val.length + w.length :=
  (sortedProduct_perm H Δ (u.val.val ++ w)).length_eq.trans (List.length_append)

theorem wallPivot_injective : Function.Injective (wallPivot H Δ ν α w hw) := by
  intro u v he
  have h : (sortedProduct H Δ (u.val.val ++ w)).val =
      (sortedProduct H Δ (v.val.val ++ w)).val :=
    congrArg (fun z => z.val.val) he
  have hp := sortedProduct_perm H Δ (u.val.val ++ w)
  rw [h] at hp
  have hr := (List.perm_append_right_iff w).mp
    (hp.symm.trans (sortedProduct_perm H Δ (v.val.val ++ w)))
  exact Subtype.ext (Subtype.ext (List.Perm.eq_of_sortedLE u.val.property v.val.property hr))

theorem wallPivot_mod_lower (u : WeightWords H Δ (ν+α)) (x : UN)
    (hx : x - word (b) w ∈ F (w.length-1)) (hl : 0 < w.length) :
    B u.val * x - B (wallPivot H Δ ν α w hw u).val ∈ F (u.val.val.length+w.length-1) := by
  have hm := mul_mem_wordFiltration (b)
    (word_mem_filtration (b) u.val.val (le_refl _)) hx
  have hp := perm_sub_mem_wordFiltration (b) (sortedProduct_perm H Δ (u.val.val++w)).symm
    (d := u.val.val.length+w.length-1) (by rw [List.length_append]; omega)
  rw [word_append] at hp
  rw [orderedMonomialBasis_apply,orderedMonomialBasis_apply]
  rw [mul_sub] at hm
  exact sub_add_sub_cancel (word (b) u.val.val * x)
    (word (b) u.val.val * word (b) w) (word (b) (sortedProduct H Δ (u.val.val ++ w)).val) ▸
      (F (u.val.val.length+w.length-1)).add_mem (wordFiltration_mono _ (by omega) hm) hp

end BGG.Verma
