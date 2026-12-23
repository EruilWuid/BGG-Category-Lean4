import BGG.Weight.RationalWeylStabilizer

/-! Zero-coroot positive roots have negative images when their wall simple roots do. -/
noncomputable section
namespace BGG.Weight.RationalWeylWallSign
open Module BGG.RootWords BGG.Weight.RationalWeylDistance BGG.Weight.RationalWeylInvariantForm

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
  [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic] (B : P.Base)

def simpleHeight : M →ₗ[ℚ] ℚ := B.toWeightBasis.constr ℚ (fun _ => 1)

theorem simpleHeight_pos_of_positive {a : ι} (ha : B.IsPos a) :
    0 < simpleHeight P B (P.root a) := by
  apply ha.induction_on_add
  · intro i hi
    change 0 < (B.toWeightBasis.constr ℚ (fun _ => 1)) (P.root (⟨i,hi⟩ : B.support))
    rw [← B.toWeightBasis_apply, Basis.constr_basis]
    norm_num
  · intro a b c hr ha hb
    rw [hr,map_add]
    exact add_pos ha (by
      change 0 < (B.toWeightBasis.constr ℚ (fun _ => 1)) (P.root (⟨b,hb⟩ : B.support))
      rw [← B.toWeightBasis_apply, Basis.constr_basis]
      norm_num)

theorem simpleHeight_neg_of_not_positive {a : ι} (ha : ¬ B.IsPos a) :
    simpleHeight P B (P.root a) < 0 := by
  letI := P.indexNeg
  have h := simpleHeight_pos_of_positive P B ((RootPairing.Base.IsPos.neg_iff_not B a).mpr ha)
  change 0 < simpleHeight P B (P.root (P.reflectionPerm a a)) at h
  rw [RootPairing.root_reflectionPerm, P.reflection_apply_self, map_neg] at h
  linarith

/-- A Weyl element sending all zero-wall simple roots to negative roots also
sends every positive root vanishing on the same chamber point to a negative root. -/
theorem image_negative_of_root_zero (x : M) (hx : Closed P B x) (w : P.weylGroup)
    (hw : ∀ i : B.support, P.coroot' i x = 0 → ¬ B.IsPos (P.weylGroupToPerm w i))
    {a : ι} (ha : B.IsPos a) (hz : P.coroot' a x = 0) :
    ¬ B.IsPos (P.weylGroupToPerm w a) := by
  let F := form P B
  have hpair (j : ι) (hj : B.IsPos j) : 0 ≤ F x (P.root j) := by
    change 0 ≤ form P B x (P.root j)
    rw [form_root]
    exact mul_nonneg (mul_nonneg (by norm_num) (nonneg_on_positive P B hx hj))
      (form_pos P B (P.ne_zero j)).le
  have hwall (i : B.support) (hi : F x (P.root i) = 0) :
      simpleHeight P B (w • P.root i) < 0 := by
    have h₀ : P.coroot' i x = 0 := by
      change form P B x (P.root i) = 0 at hi
      rw [form_root] at hi
      have h₁ := (mul_eq_zero.mp hi).resolve_right (form_pos P B (P.ne_zero i)).ne'
      exact (mul_eq_zero.mp h₁).resolve_left (by norm_num)
    rw [RootPairing.weylGroup_apply_root]
    exact simpleHeight_neg_of_not_positive P B (hw i h₀)
  have hn : ∀ j : ι, B.IsPos j → F x (P.root j) = 0 → simpleHeight P B (w • P.root j) < 0 := by
    intro j hj
    suffices B.IsPos j ∧ (F x (P.root j) = 0 → simpleHeight P B (w • P.root j) < 0) from this.2
    apply hj.induction_on_add
    · intro k hk
      exact ⟨B.isPos_of_mem_support hk,hwall ⟨k,hk⟩⟩
    · intro u v z hr hu hv
      have hpv := B.isPos_of_mem_support hv
      have hpz : B.IsPos z := by
        by_contra hbad
        have hh := simpleHeight_neg_of_not_positive P B hbad
        rw [hr,map_add] at hh
        linarith [simpleHeight_pos_of_positive P B hu.1, simpleHeight_pos_of_positive P B hpv]
      refine ⟨hpz,?_⟩
      intro hzero
      rw [hr,map_add] at hzero
      have hzu : F x (P.root u) = 0 := by linarith [hpair u hu.1, hpair v hpv]
      have hzv : F x (P.root v) = 0 := by linarith [hpair u hu.1, hpair v hpv]
      rw [hr,smul_add,map_add]
      exact add_neg (hu.2 hzu) (hwall ⟨v,hv⟩ hzv)
  have hzero : F x (P.root a) = 0 := by
    change form P B x (P.root a) = 0
    rw [form_root, hz, mul_zero, zero_mul]
  have hneg := hn a ha hzero
  rw [RootPairing.weylGroup_apply_root] at hneg
  exact fun hpos => (not_lt_of_ge (simpleHeight_pos_of_positive P B hpos).le) hneg

end BGG.Weight.RationalWeylWallSign
