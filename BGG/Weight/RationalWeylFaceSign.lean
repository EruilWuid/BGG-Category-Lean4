import BGG.Weight.RationalWeylWallSign

/-! Coroot signs under specialization to a closed face. -/

noncomputable section

namespace BGG.Weight.RationalWeylDistance

open BGG.RootWords RationalWeylInvariantForm

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
  [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic] (B : P.Base)

/-- A zero positive coroot on the source remains zero on the closure of its face. -/
theorem zero_on_positive_of_face {x y : M} (h : InFaceClosure P B x y) {a : ι}
    (ha : B.IsPos a) (hx : P.coroot' a x = 0) : P.coroot' a y = 0 := by
  have sameWall (j : ι) (t : M) : form P B t (P.root j) = 0 ↔ P.coroot' j t = 0 := by
    rw [form_root]
    have hr := (form_pos P B (P.ne_zero j)).ne'
    simp only [mul_eq_zero,hr,or_false,show (1/2 : ℚ) ≠ 0 by norm_num,false_or]
  have sourceNonneg (j : ι) (hj : B.IsPos j) : 0 ≤ form P B x (P.root j) := by
    rw [form_root]
    exact mul_nonneg (mul_nonneg (by norm_num) (nonneg_on_positive P B h.1 hj))
      (form_pos P B (P.ne_zero j)).le
  have hp : B.IsPos a ∧ (form P B x (P.root a) = 0 → form P B y (P.root a) = 0) := by
    apply ha.induction_on_add
    · intro j hj
      exact ⟨B.isPos_of_mem_support hj,fun hz =>
        (sameWall j y).mpr (h.2.2 ⟨j,hj⟩ ((sameWall j x).mp hz))⟩
    · intro j k l hroot hj hk
      have hpos := B.isPos_of_mem_support hk
      refine ⟨?_,?_⟩
      · by_contra hneg
        have hn := RationalWeylWallSign.simpleHeight_neg_of_not_positive P B hneg
        rw [hroot,map_add] at hn
        linarith [RationalWeylWallSign.simpleHeight_pos_of_positive P B hj.1,
          RationalWeylWallSign.simpleHeight_pos_of_positive P B hpos]
      · intro hz
        rw [hroot,map_add] at hz ⊢
        rw [hj.2 (by linarith [sourceNonneg j hj.1,sourceNonneg k hpos]),
          (sameWall k y).mpr (h.2.2 ⟨k,hk⟩ ((sameWall k x).mp
            (by linarith [sourceNonneg j hj.1,sourceNonneg k hpos]))),add_zero]
  exact (sameWall a y).mp (hp.2 ((sameWall a x).mpr hx))

/-- Negative roots have nonpositive values throughout a closed dominant chamber. -/
theorem nonpos_on_negative {x : M} (hx : Closed P B x) {j : ι}
    (hj : ¬ B.IsPos j) : P.coroot' j x ≤ 0 := by
  letI := P.indexNeg
  have hh := nonneg_on_positive P B hx ((RootPairing.Base.IsPos.neg_iff_not B j).mpr hj)
  change 0 ≤ P.toLinearMap x (P.coroot (P.reflectionPerm j j)) at hh
  rw [RootPairing.coroot_reflectionPerm, P.coreflection_apply_self,map_neg] at hh
  exact neg_nonneg.mp hh

/-- Along a Weyl translate of the face, strict positive source values specialize to
nonnegative target values. -/
theorem nonneg_of_pos_in_translated_face {x y : M} (h : InFaceClosure P B x y)
    (w : P.weylGroup) (a : ι) (ha : 0 < P.coroot' a (w • x)) :
    0 ≤ P.coroot' a (w • y) := by
  rw [coroot_smul] at ha ⊢
  have hp : B.IsPos (P.weylGroupToPerm w⁻¹ a) := by
    by_contra hn
    exact (not_lt_of_ge (nonpos_on_negative P B h.1 hn)) ha
  exact nonneg_on_positive P B h.2.1 hp

end BGG.Weight.RationalWeylDistance

