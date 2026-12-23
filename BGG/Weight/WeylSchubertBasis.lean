import BGG.Weight.WeylSchubertPolynomials

/-! The actual polynomial algebra is free over its ordinary Weyl invariants. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "R" => ordinaryInvariants H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "D" => weylDividedDifference H Δ
local notation "S" => schubertPolynomial H Δ
local notation "len" => weylLength H Δ

local instance finiteWeyl : Finite W := by
  let := Center.rootAutomorphism_finite (rootSystem H)
  infer_instance
local instance fintypeWeyl : Fintype W := Fintype.ofFinite W

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

/-- Extract a coefficient at maximum support length using the actual divided difference. -/
private theorem dividedDifference_schubertSum (v : W) (c : W → R)
    (hc : ∀ w : W, len v < len w → c w = 0) :
    D v (∑ w : W, c w • S w) = (c v).val := by
  let f := invariantLinearDividedDifference H Δ v
  change f (∑ w : W, c w • S w) = _
  rw [map_sum,Finset.sum_eq_single v]
  · rw [map_smul]
    change c v • D v (S v) = _
    rw [dividedDifference_schubertPolynomial H Δ v v le_rfl,if_pos rfl]
    change (c v).val * 1 = _
    rw [mul_one]
  · intro w _ hw
    by_cases h : len w ≤ len v
    · rw [map_smul]
      change c w • D v (S w) = _
      rw [dividedDifference_schubertPolynomial H Δ v w h,if_neg (Ne.symm hw),smul_zero]
    · rw [hc w (Nat.lt_of_not_ge h),zero_smul,map_zero]
  · simp

/-- The actual Weyl polynomial representatives are linearly independent over the invariants. -/
theorem schubertPolynomial_linearIndependent : LinearIndependent R (S) := by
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
    rwa [sub_add_cancel] at h

/-- The representatives span the actual polynomial algebra over the ordinary Weyl invariants. -/
theorem schubertPolynomial_span : Submodule.span R (Set.range (S)) = ⊤ := by
  apply top_unique
  intro p _
  apply mem_span_schubert_of_vanishing H Δ (len w₀+1) p
  intro w h
  exact False.elim ((not_le_of_gt (Nat.lt_succ_of_le (weylLength_le_longest H Δ w))) h)

/-- An explicit invariant-linear basis of the actual polynomial representation indexed by the Weyl group. -/
def schubertBasis : Basis W R A :=
  Basis.mk (schubertPolynomial_linearIndependent H Δ) (ge_of_eq (schubertPolynomial_span H Δ))

theorem schubertBasis_apply (w : W) : schubertBasis H Δ w = S w := Basis.mk_apply _ _ _

end BGG.Center.WeylReflectionPolynomial
