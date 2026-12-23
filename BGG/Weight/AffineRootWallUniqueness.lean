import BGG.Weight.AffineRootWalls
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! An actual integer root hyperplane determines its actual affine reflection uniquely. -/
noncomputable section
namespace BGG.RootAffine
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [P.IsCrystallographic]
variable [P.IsReduced] [Finite ι]

/-- A common genuine affine root wall forces proportional actual coroots. -/
theorem coroot_proportional_of_affineRootWall_eq (a b : ι) (n m : ℤ)
    (hw : affineRootWall P a n = affineRootWall P b m) :
    ∃ c : K, P.coroot b = c • P.coroot a := by
  let f := P.coroot' a
  let g := P.coroot' b
  let u : M := (1 / 2 : K) • P.root a
  have hu : f u = 1 := by
    simp [f, u, RootPairing.coroot_root_two]
  let p : M := (n : K) • u
  have hp : f p = (n : K) := by simp [p,hu]
  have hp' : g p = (m : K) := by
    have hmem : p ∈ affineRootWall P a n := hp
    rw [hw] at hmem
    exact hmem
  have he (v : M) : g v = g u * f v := by
    have hv : p + (v - f v • u) ∈ affineRootWall P a n := by
      change f (p + (v - f v • u)) = (n : K)
      simp [map_add,map_sub,map_smul,hp,hu]
    rw [hw] at hv
    change g (p + (v - f v • u)) = (m : K) at hv
    simp only [map_add,map_sub,map_smul,smul_eq_mul,hp'] at hv
    linear_combination hv
  refine ⟨g u, ?_⟩
  apply P.flip.toPerfPair.injective
  change P.toLinearMap.flip (P.coroot b) = P.toLinearMap.flip (g u • P.coroot a)
  rw [map_smul]
  ext v
  exact he v

/-- Equal actual affine root walls have equal or opposite actual roots and coroots. -/
theorem roots_eq_or_neg_of_affineRootWall_eq (a b : ι) (n m : ℤ)
    (hw : affineRootWall P a n = affineRootWall P b m) :
    (P.root b = P.root a ∧
      P.coroot b = P.coroot a) ∨
    (P.root b = -P.root a ∧
      P.coroot b = -P.coroot a) := by
  obtain ⟨c,hc⟩ := coroot_proportional_of_affineRootWall_eq P a b n m hw
  have hdep : ¬ LinearIndependent K ![P.coroot b, P.coroot a] := by
    rw [LinearIndependent.pair_iff]
    intro h
    have ht := h 1 (-c) (by rw [hc]; simp)
    exact one_ne_zero ht.1
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := P.flip) b a hdep with h | h
  · have hi : b = a := P.coroot.injective h
    subst b
    exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨P.root_eq_neg_iff.mpr
      (P.coroot_eq_neg_iff.mp h),h⟩

/-- Each actual integer affine root wall is nonempty. -/
theorem affineRootWall_nonempty (a : ι) (n : ℤ) :
    (affineRootWall P a n).Nonempty := by
  refine ⟨((n : K) / 2) • P.root a, ?_⟩
  change P.coroot' a (((n : K) / 2) • P.root a) = _
  simp [RootPairing.coroot_root_two]

/-- Equal geometric root walls give equal genuine affine reflections, including opposite labels. -/
theorem affineRootReflection_eq_of_wall_eq (a b : ι) (n m : ℤ)
    (hw : affineRootWall P a n = affineRootWall P b m) :
    reflection P a n = reflection P b m := by
  obtain ⟨p,hp⟩ := affineRootWall_nonempty P a n
  have hp' : p ∈ affineRootWall P b m := hw ▸ hp
  change P.coroot' a p = (n : K) at hp
  change P.coroot' b p = (m : K) at hp'
  rcases roots_eq_or_neg_of_affineRootWall_eq P a b n m hw with h | h
  · have hi : b = a := P.coroot.injective h.2
    subst b
    have hn : n = m := by exact_mod_cast hp.symm.trans hp'
    subst m
    rfl
  · have hm : m = -n := by
      have he : (m : K) = -(n : K) := by
        rw [← hp']
        change P.toLinearMap p (P.coroot b) = _
        rw [h.2,map_neg]
        exact congrArg Neg.neg hp
      exact_mod_cast he
    subst m
    apply Equiv.ext
    intro x
    simp only [reflection_apply,RootPairing.reflection_apply]
    change x - P.coroot' a x • P.root a +
      n • P.root a =
      x - P.coroot' b x • P.root b +
        (-n) • P.root b
    rw [h.1]
    have hc : P.coroot' b x = - P.coroot' a x := by
      change P.toLinearMap x (P.coroot b) = _
      rw [h.2,map_neg]
      rfl
    rw [hc]
    simp

end BGG.RootAffine



