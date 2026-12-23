import BGG.Weight.WeylHomogeneousSchubertBasis

/-! A homogeneous basis over the full ring of ordinary Weyl invariants.
The divided-difference extraction argument applies to the top homogeneous
parts of the Schubert representatives, with the same length bounds. -/
noncomputable section

namespace BGG.Center.WeylReflectionPolynomial.Chevalley

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "R" => ordinaryInvariants H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "D" => weylDividedDifference H Δ
local notation "S" => homogeneousSchubertPolynomial H Δ
local notation "len" => weylLength H Δ

attribute [local instance] finiteWeyl fintypeWeyl
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000


theorem evaluate_top (v w : W) (h : len w ≤ len v) :
    D v (S w) = if v=w then 1 else 0 := by
  rcases h.eq_or_lt with he|he
  · rw [homogeneousSchubertPolynomial,show len w = 0+len v by omega,
      weylDividedDifference_homogeneousComponent,dividedDifference_schubertPolynomial H Δ v w h]
    split_ifs
    · exact homogeneousComponent_eq_self (isHomogeneous_one _ _)
    · exact map_zero _
  · have hn : v ≠ w := fun e => he.ne (congrArg (len) e.symm)
    rw [ite_eq_right hn]
    exact weylDividedDifference_eq_zero_of_degree_lt H Δ v _
      ((homogeneousSchubertPolynomial_isHomogeneous H Δ w).totalDegree_le.trans_lt he)

theorem unit_polynomial : S 1 = 1 := by
  have h := evaluate_top H Δ 1 1 le_rfl
  rw [weylDividedDifference_one,ite_eq_left rfl] at h
  exact h

/-- Extract a coefficient at maximum support length using the actual divided difference. -/
private theorem dividedDifference_schubertSum (v : W) (c : W → R)
    (hc : ∀ w : W, len v < len w → c w = 0) :
    D v (∑ w : W, c w • S w) = (c v).val := by
  let f := invariantLinearDividedDifference H Δ v
  change f (∑ w : W, c w • S w) = _
  rw [map_sum,Finset.sum_eq_single v]
  · rw [map_smul]
    change c v • D v (S v) = _
    rw [evaluate_top H Δ v v le_rfl,ite_eq_left rfl]
    change (c v).val * 1 = _
    rw [mul_one]
  · intro w _ hw
    by_cases h : len w ≤ len v
    · rw [map_smul]
      change c w • D v (S w) = _
      rw [evaluate_top H Δ v w h,ite_eq_right (Ne.symm hw),smul_zero]
    · rw [hc w (Nat.lt_of_not_ge h),zero_smul,map_zero]
  · simp

/-- The actual Weyl polynomial representatives are linearly independent over the invariants. -/
theorem homogeneous_independent : LinearIndependent R (S) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc w
  by_contra hw
  let t := (Finset.univ : Finset W).filter (fun v => c v ≠ 0)
  have ht : t.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩
  obtain ⟨v,hv,hvmax⟩ := Finset.exists_max_image t (weylLength H Δ) ht
  have hlong (z : W) (hz : len v < len z) : c z = 0 := by
    by_contra hn
    exact (not_le_of_gt hz) (hvmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  have he := congrArg (D v) hc
  rw [dividedDifference_schubertSum H Δ v c hlong,map_zero] at he
  exact (Finset.mem_filter.mp hv).2 (Subtype.ext he)

/-- Subtracting invariant multiples of the top-length representatives reduces the vanishing level. -/
private theorem mem_span_schubert_of_vanishing (d : ℕ) (p : A)
    (hp : ∀ w : W, d ≤ len w → D w p = 0) : p ∈ Submodule.span R (Set.range (S)) := by
  induction d generalizing p with
  | zero =>
    have h := hp 1 (Nat.zero_le _)
    rw [weylDividedDifference_one] at h
    rw [h]
    exact Submodule.zero_mem _
  | succ d ih =>
    let c (w : W) : R := if hw : len w = d then
      ⟨D w p,dividedDifference_mem_invariants_of_longer_zero H Δ w p
        (fun v hv => hp v (by omega))⟩ else 0
    let z := ∑ w : W, c w • S w
    have hz : z ∈ Submodule.span R (Set.range (S)) := by
      apply Submodule.sum_mem
      intro w _
      exact Submodule.smul_mem _ (c w) (Submodule.subset_span ⟨w,rfl⟩)
    have hr (w : W) (hw : d ≤ len w) : D w (p-z) = 0 := by
      have hlong (v : W) (hv : len w < len v) : c v = 0 := by
        simp [c,show len v ≠ d by omega]
      rw [map_sub,show D w z = (c w).val from dividedDifference_schubertSum H Δ w c hlong]
      by_cases he : len w = d
      · simp [c,he]
      · simp [c,he,hp w (by omega)]
    have h := Submodule.add_mem _ (ih (p-z) hr) hz
    rw [sub_add_cancel] at h
    exact h

/-- The representatives span the actual polynomial algebra over the ordinary Weyl invariants. -/
theorem homogeneous_span : Submodule.span R (Set.range (S)) = ⊤ := by
  apply top_unique
  intro p _
  apply mem_span_schubert_of_vanishing H Δ (len w₀+1) p
  intro w h
  exact False.elim ((not_le_of_gt (Nat.lt_succ_of_le (weylLength_le_longest H Δ w))) h)

/-- An explicit invariant-linear basis of the actual polynomial representation indexed by the Weyl group. -/
def homogeneousBasis : Basis W R A :=
  Basis.mk (homogeneous_independent H Δ) (ge_of_eq (homogeneous_span H Δ))

theorem homogeneousBasis_apply (w : W) : homogeneousBasis H Δ w = S w := Basis.mk_apply _ _ _

theorem homogeneousBasis_one : homogeneousBasis H Δ 1 = 1 := by
  rw [homogeneousBasis_apply,unit_polynomial]

theorem homogeneousBasis_degree (w : W) :
    (homogeneousBasis H Δ w).IsHomogeneous (len w) := by
  rw [homogeneousBasis_apply]
  exact homogeneousSchubertPolynomial_isHomogeneous H Δ w

end BGG.Center.WeylReflectionPolynomial.Chevalley
