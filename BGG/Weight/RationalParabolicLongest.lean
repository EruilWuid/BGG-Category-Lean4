import BGG.Weight.RationalWeylChambers
import BGG.Weight.LongestWeyl

/-! Longest elements of the chamber point stabilizer and their relative upper faces. -/

noncomputable section

namespace BGG.Weight.RationalWeylStabilizer

open BGG.RootWords RationalWeylDistance RationalWeylWallSign
open scoped Classical

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
  [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic] (C : P.Base)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- A maximum-length element in the point stabilizer reverses all positive roots on its zero walls. -/
theorem exists_maximal_stabilizer (y : M) (hy : Closed P C y) :
    ∃ w : P.weylGroup, w • y = y ∧
      (∀ v : P.weylGroup, v • y = y → length P C v ≤ length P C w) ∧
      ∀ a : ι, C.IsPos a → P.coroot' a y=0 → ¬ C.IsPos (P.weylGroupToPerm w a) := by
  letI := Center.rootAutomorphism_finite P
  let F := MulAction.stabilizer P.weylGroup y
  letI := Fintype.ofFinite F
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image (Finset.univ : Finset F)
    (fun a : F => length P C a.val) Finset.univ_nonempty
  have hwfix : w.val • y = y := w.property
  have hmax (v : P.weylGroup) (hv : v • y = y) : length P C v ≤ length P C w.val :=
    hw (⟨v,hv⟩ : F) (Finset.mem_univ _)
  refine ⟨w.val,hwfix,hmax,?_⟩
  intro a ha hz
  apply image_negative_of_root_zero P C y hy w.val _ ha hz
  intro i hi hp
  have hsimple : simple P C i • y = y := by
    change P.reflection i y = y
    rw [P.reflection_apply,hi,zero_smul,sub_zero]
  have hfix : (w.val*simple P C i) • y = y := by rw [mul_smul,hsimple,hwfix]
  have hle := hmax _ hfix
  rw [length_eq_card_inversions, length_eq_card_inversions,
    card_inversions_mul_simple_of_isPos P C w.val i hp] at hle
  omega

/-- Longest times the maximal point stabilizer puts the transported face on the
upper side relative to the positive system opposite to the chosen chamber. -/
theorem longest_product_upper {x y : M} (hf : InFaceClosure P C x y)
    (s : P.weylGroup) (hs : ∀ a : ι, C.IsPos a → P.coroot' a y=0 →
      ¬ C.IsPos (P.weylGroupToPerm s a))
    (a : ι) (ha : ¬ C.IsPos a)
    (ha0 : P.coroot' a ((longest P C*s) • y)=0) :
    P.coroot' a ((longest P C*s) • x) ≤ 0 := by
  let w := longest P C*s
  let b := P.weylGroupToPerm w⁻¹ a
  change P.coroot' a (w • y) = 0 at ha0
  rw [coroot_smul] at ha0 ⊢
  by_contra! hpos
  have hb : C.IsPos b := by
    by_contra hn
    exact (not_lt_of_ge (nonpos_on_negative P C hf.1 hn)) hpos
  have hn := (sign_of_max_length P C (longest P C) (length_longest P C) _).mpr (hs b hb ha0)
  have he : P.weylGroupToPerm (longest P C) (P.weylGroupToPerm s b) = a := by
    change P.weylGroupToPerm w b = a
    simp [b,map_inv]
  exact ha (he ▸ hn)

/-- The longest element moves a closed point to the dominant side for the opposite positive system. -/
theorem longest_opposite_nonneg (y : M) (hy : Closed P C y)
    (a : ι) (ha : ¬ C.IsPos a) :
    0 ≤ P.coroot' a (longest P C • y) := by
  rw [coroot_smul]
  apply nonneg_on_positive P C hy
  apply (sign_of_max_length P C (longest P C)⁻¹ _ a).mpr ha
  intro v
  rw [length_inv]
  exact length_longest P C v

end BGG.Weight.RationalWeylStabilizer

