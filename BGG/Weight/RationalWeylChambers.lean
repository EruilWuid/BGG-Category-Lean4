import BGG.Weight.RationalWeylFaceSign

/-! Existence and rigidity of closed rational Weyl chambers. -/

noncomputable section

namespace BGG.Weight.RationalWeylChambers

open Module BGG.RootWords RationalWeylDistance RationalWeylWallSign RationalWeylInvariantForm
open scoped Classical

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
  [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic] (B : P.Base)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- A linear form with strictly positive root values finds a closed chamber by orbit maximization. -/
theorem exists_closed (x : M) : ∃ w : P.weylGroup, Closed P B (w • x) := by
  letI := Center.rootAutomorphism_finite P
  letI := Fintype.ofFinite P.weylGroup
  let f := simpleHeight P B
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image (Finset.univ : Finset P.weylGroup)
    (fun w => f (w • x)) Finset.univ_nonempty
  refine ⟨w,?_⟩
  intro i
  have hi : 0 < f (P.root i) := simpleHeight_pos_of_positive P B (B.isPos_of_mem_support i.property)
  have h := hw (simple P B i*w) (Finset.mem_univ _)
  change f ((simple P B i*w) • x) ≤ f (w • x) at h
  rw [mul_smul] at h
  change f (P.reflection i (w • x)) ≤ _ at h
  let q := P.coroot' i (w • x)
  have he : f (q • P.root i) = q*f (P.root i) := f.map_smul q (P.root i)
  rw [RootPairing.reflection_apply,map_sub,show P.coroot' i (w • x)=q from rfl,he] at h
  have hp : 0 ≤ q*f (P.root i) := by linarith only [h]
  change 0 ≤ q
  by_contra! hn
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos hn hi)

/-- Two orbit points in the same closed chamber are equal. -/
theorem eq_of_closed {x y : M} (hx : Closed P B x) (hy : Closed P B y)
    (w : P.weylGroup) (h : w • x = y) : x = y := by
  let f := simpleHeight P B
  have hf (i : B.support) : 0 < f (P.root i) :=
    simpleHeight_pos_of_positive P B (B.isPos_of_mem_support i.property)
  have hface (z : M) (i : B.support) (he : f (P.root i)=0) : P.coroot' i z=0 :=
    False.elim ((hf i).ne' he)
  have hu := linearForm_max_rigid P B x hx f (fun i => (hf i).le) (hface x) w
  have hv := linearForm_max_rigid P B y hy f (fun i => (hf i).le) (hface y) w⁻¹
  have hwy : w⁻¹ • y = x := by rw [← h,inv_smul_smul]
  have hle : f x ≤ f y := hwy ▸ hv.1
  have hge : f y ≤ f x := h ▸ hu.1
  have heq : f (w • x) = f x := by rw [h]; exact le_antisymm hge hle
  exact (hu.2 heq).symm.trans h

/-- A vector with strictly positive root values on a given base and all its positive roots. -/
theorem exists_strictly_positive : ∃ x : M, ∀ i : ι, B.IsPos i → 0 < P.coroot' i x := by
  let f := B.toCoweightBasis.constr ℚ (fun _ => (1:ℚ))
  let x := P.toLinearMap.toPerfPair.symm f
  have hx (i : B.support) : P.coroot' i x = 1 := by
    change P.toLinearMap (P.toLinearMap.toPerfPair.symm f) (P.coroot i) = _
    have he := congrArg (fun e : N →ₗ[ℚ] ℚ => e (P.coroot i))
      (P.toLinearMap.toPerfPair.apply_symm_apply f)
    change P.toLinearMap (P.toLinearMap.toPerfPair.symm f) (P.coroot i) = f (P.coroot i) at he
    rw [he,← B.toCoweightBasis_apply]
    change (B.toCoweightBasis.constr ℚ (fun _ => (1:ℚ))) (B.toCoweightBasis i) = 1
    rw [Basis.constr_basis]
  refine ⟨x,?_⟩
  intro a ha
  have hp : 0 < form P B x (P.root a) := by
    apply ha.induction_on_add
    · intro i hi
      rw [form_root, hx ⟨i,hi⟩]
      exact mul_pos (by norm_num) (form_pos P B (P.ne_zero i))
    · intro u i v hr hu hi
      rw [hr,map_add,form_root P B i, hx ⟨i,hi⟩]
      exact add_pos hu (mul_pos (by norm_num) (form_pos P B (P.ne_zero i)))
  rw [form_root] at hp
  by_contra! hz
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℚ) ≤ 1/2) hz)
    (form_pos P B (P.ne_zero a)).le)) hp

/-- A sufficiently small displacement retains the signs of all nonzero finite coroot values. -/
theorem exists_small_step (y z : M) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ a : ι,
      (0 < P.coroot' a y → 0 < P.coroot' a (y-ε • z)) ∧
      (P.coroot' a y < 0 → P.coroot' a (y-ε • z) < 0) := by
  let f (a : ι) : ℚ :=
    if P.coroot' a y=0 then 1 else |P.coroot' a y| / (|P.coroot' a z|+1)
  have hp (a : ι) : 0 < f a := by
    change 0 < (if P.coroot' a y=0 then 1 else |P.coroot' a y| / (|P.coroot' a z|+1))
    by_cases h : P.coroot' a y=0
    · rw [if_pos h]; norm_num
    · rw [if_neg h]
      exact div_pos (abs_pos.mpr h) (add_pos_of_nonneg_of_pos (abs_nonneg (P.coroot' a z)) zero_lt_one)
  let F : Finset ℚ := insert 1 (Finset.univ.image f)
  have hf : F.Nonempty := by simp [F]
  let ε := F.min' hf
  have hε : 0 < ε := by
    have hm : ε ∈ F := F.min'_mem hf
    change ε ∈ insert 1 (Finset.univ.image f) at hm
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]; norm_num
    · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
      exact ha ▸ hp a
  refine ⟨ε,hε,?_⟩
  intro a
  have hle : ε ≤ f a := F.min'_le (f a) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩))
  have hprod (h : P.coroot' a y≠0) : ε * |P.coroot' a z| < |P.coroot' a y| := by
    have hden : 0 < |P.coroot' a z|+1 := by linarith [abs_nonneg (P.coroot' a z)]
    have hq : ε ≤ |P.coroot' a y| / (|P.coroot' a z|+1) := by simpa only [f,if_neg h] using hle
    have hh := (le_div_iff₀ hden).mp hq
    linarith only [hh,hε]
  rw [map_sub,map_smul,smul_eq_mul]
  constructor
  · intro h
    have hb := mul_le_mul_of_nonneg_left (le_abs_self (P.coroot' a z)) hε.le
    have hn := hprod h.ne'
    rw [abs_of_pos h] at hn
    linarith
  · intro h
    have hb := mul_le_mul_of_nonneg_left (neg_abs_le (P.coroot' a z)) hε.le
    have hn := hprod h.ne
    rw [abs_of_neg h] at hn
    linarith

/-- The root with reversed sign has the opposite coroot evaluation. -/
theorem coroot_opposite (x : M) (a : ι) :
    P.coroot' (P.reflectionPerm a a) x = -P.coroot' a x := by
  change P.toLinearMap x (P.coroot (P.reflectionPerm a a)) = -(P.toLinearMap x (P.coroot a))
  rw [RootPairing.coroot_reflectionPerm,P.coreflection_apply_self,map_neg]

/-- On the zero walls of a fixed target, choose the negative side of every
positive root. Orbit points in the resulting closed chamber coincide. -/
theorem eq_of_common_upper_side (y x x' : M) (v : P.weylGroup) (hv : v • x = x')
    (hpos : ∀ a : ι, 0 < P.coroot' a y → 0 ≤ P.coroot' a x)
    (hpos' : ∀ a : ι, 0 < P.coroot' a y → 0 ≤ P.coroot' a x')
    (hzero : ∀ a : ι, B.IsPos a → P.coroot' a y = 0 → P.coroot' a x ≤ 0)
    (hzero' : ∀ a : ι, B.IsPos a → P.coroot' a y = 0 → P.coroot' a x' ≤ 0) : x = x' := by
  obtain ⟨z,hz⟩ := exists_strictly_positive P B
  obtain ⟨ε,hε,hs⟩ := exists_small_step P y z
  let t := y-ε • z
  have ht (a : ι) : P.coroot' a t = P.coroot' a y-ε*P.coroot' a z := by
    exact (P.coroot' a).map_sub y (ε • z) |>.trans
      (congrArg (fun r : ℚ => P.coroot' a y-r) ((P.coroot' a).map_smul ε z))
  letI := P.indexNeg
  have hzneg (a : ι) (ha : ¬ B.IsPos a) : P.coroot' a z < 0 := by
    have hh := hz (-a) ((RootPairing.Base.IsPos.neg_iff_not B a).mpr ha)
    change 0 < P.coroot' (P.reflectionPerm a a) z at hh
    rw [coroot_opposite] at hh
    exact neg_pos.mp hh
  have htne (a : ι) : P.coroot' a t ≠ 0 := by
    rcases lt_trichotomy (P.coroot' a y) 0 with h | h | h
    · exact ((hs a).2 h).ne
    · rw [ht,h,zero_sub]
      by_cases hp : B.IsPos a
      · exact neg_ne_zero.mpr (mul_pos hε (hz a hp)).ne'
      · exact neg_ne_zero.mpr (mul_neg_of_pos_of_neg hε (hzneg a hp)).ne
    · exact ((hs a).1 h).ne'
  obtain ⟨w,hw⟩ := exists_closed P B t
  have same (u : M)
      (hu : ∀ a : ι, 0 < P.coroot' a y → 0 ≤ P.coroot' a u)
      (hu0 : ∀ a : ι, B.IsPos a → P.coroot' a y=0 → P.coroot' a u ≤ 0) :
      Closed P B (w • u) := by
    intro i
    let a := P.weylGroupToPerm w⁻¹ i
    have hat : 0 < P.coroot' a t := by
      have hi := hw i
      rw [coroot_smul] at hi
      exact lt_of_le_of_ne hi (htne a).symm
    rw [coroot_smul]
    rcases lt_trichotomy (P.coroot' a y) 0 with h | h | h
    · exact False.elim ((not_lt_of_ge hat.le) ((hs a).2 h))
    · have hneg : ¬ B.IsPos a := by
        intro hp
        rw [ht,h,zero_sub] at hat
        exact (not_lt_of_ge (neg_nonpos.mpr (mul_pos hε (hz a hp)).le)) hat
      have hc := hu0 (-a) ((RootPairing.Base.IsPos.neg_iff_not B a).mpr hneg)
        (by change P.coroot' (P.reflectionPerm a a) y = 0; rw [coroot_opposite,h,neg_zero])
      change P.coroot' (P.reflectionPerm a a) u ≤ 0 at hc
      rw [coroot_opposite] at hc
      exact neg_nonpos.mp hc
    · exact hu a h
  have he := eq_of_closed P B (same x hpos hzero) (same x' hpos' hzero') (w*v*w⁻¹) (by
    rw [mul_smul,mul_smul,inv_smul_smul,hv])
  exact (MulAction.injective w) he

end BGG.Weight.RationalWeylChambers

