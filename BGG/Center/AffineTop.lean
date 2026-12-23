import BGG.Center.PowerSpanCoordinates

/-! Highest homogeneous components of affine polynomial substitutions. -/
noncomputable section
namespace BGG.Center
open MvPolynomial
variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ]

/-- The highest component of a power of an affine linear form. -/
theorem homogeneousComponent_affine_pow {q : MvPolynomial σ K}
    (hq : q.IsHomogeneous 1) (c : K) (d : ℕ) :
    homogeneousComponent d ((q + C c)^d) = q^d := by
  classical
  rw [add_pow, map_sum]
  rw [Finset.sum_eq_single d]
  · simp only [tsub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    exact homogeneousComponent_eq_self (by simpa using hq.pow d)
  · intro j hj hjd
    have hh : (q^j * C c^(d-j) * (d.choose j : MvPolynomial σ K)).IsHomogeneous j := by
      convert ((hq.pow j).mul ((isHomogeneous_C σ c).pow (d-j))).mul
        (show (d.choose j : MvPolynomial σ K).IsHomogeneous 0 from by simpa using isHomogeneous_C σ (d.choose j : K)) using 1 <;> simp
    rw [homogeneousComponent_of_mem hh, if_neg (Ne.symm hjd)]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim

/-- Affine and linear substitutions have the same highest homogeneous action on
any homogeneous polynomial. The degree bound is included for subsequent degree induction. -/
theorem affine_homogeneous_top
    (F G : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) (c : σ → K)
    (hF : ∀ i, F (X i) = G (X i) + C (c i))
    (hG : ∀ i, (G (X i)).IsHomogeneous 1)
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (F p).totalDegree ≤ d ∧ homogeneousComponent d (F p) = G p := by
  classical
  have hspan := homogeneous_mem_span_nat_powers d hp
  clear hp
  induction hspan using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a,rfl⟩ := hp
    let q := G (coordinateLinearForm (fun i => (a i : K)))
    let r : K := ∑ i, (a i : K) * c i
    have hq : q.IsHomogeneous 1 := by
      apply algHom_preserves_homogeneous G hG
      apply (homogeneousSubmodule σ K 1).sum_mem
      intro i hi
      exact (homogeneousSubmodule σ K 1).smul_mem _ (isHomogeneous_X K i)
    have he : F (coordinateLinearForm (fun i => (a i : K))) = q + C r := by
      simp only [coordinateLinearForm, map_sum, map_smul, hF, smul_add, Finset.sum_add_distrib, q, r]
      congr 1
      simp only [map_sum, map_mul, algebraMap_eq, smul_eq_C_mul]
    rw [map_pow, he]
    constructor
    · apply (totalDegree_pow _ _).trans
      have hdeg : (q+C r).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le hq.totalDegree_le (by simp))
      simpa only [mul_one] using Nat.mul_le_mul_left d hdeg
    · rw [homogeneousComponent_affine_pow hq, map_pow]
  | zero => simp
  | add p q hp hq ihp ihq =>
    rw [map_add, map_add, map_add]
    exact ⟨(totalDegree_add _ _).trans (max_le ihp.1 ihq.1), congrArg₂ (·+·) ihp.2 ihq.2⟩
  | smul a p hp ih =>
    rw [map_smul, map_smul, map_smul]
    exact ⟨(totalDegree_smul_le _ _).trans ih.1, congrArg (a • ·) ih.2⟩

/-- Affine substitutions do not increase total degree. -/
theorem affine_totalDegree_le
    (F G : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) (c : σ → K)
    (hF : ∀ i, F (X i) = G (X i) + C (c i))
    (hG : ∀ i, (G (X i)).IsHomogeneous 1) (p : MvPolynomial σ K) :
    (F p).totalDegree ≤ p.totalDegree := by
  have he : F p = ∑ j ∈ Finset.range (p.totalDegree+1), F (homogeneousComponent j p) := by
    rw [← map_sum, sum_homogeneousComponent]
  rw [he]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro j hj
  exact (affine_homogeneous_top F G c hF hG
    (homogeneousComponent_isHomogeneous j p)).1.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

/-- At any upper degree bound, the homogeneous component of an affine substitution
is obtained by applying its linear part to that homogeneous component. -/
theorem affine_homogeneousComponent
    (F G : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) (c : σ → K)
    (hF : ∀ i, F (X i) = G (X i) + C (c i))
    (hG : ∀ i, (G (X i)).IsHomogeneous 1) (p : MvPolynomial σ K)
    (d : ℕ) (hd : p.totalDegree ≤ d) :
    homogeneousComponent d (F p) = G (homogeneousComponent d p) := by
  classical
  have he : homogeneousComponent d (F p) =
      ∑ j ∈ Finset.range (p.totalDegree+1), homogeneousComponent d (F (homogeneousComponent j p)) := by
    rw [← map_sum, ← map_sum, sum_homogeneousComponent]
  rw [he, Finset.sum_eq_single d]
  · exact (affine_homogeneous_top F G c hF hG (homogeneousComponent_isHomogeneous d p)).2
  · intro j hj hjd
    apply homogeneousComponent_eq_zero
    exact (affine_homogeneous_top F G c hF hG (homogeneousComponent_isHomogeneous j p)).1.trans_lt
      (lt_of_le_of_ne ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hd) hjd)
  · intro hnot
    have hlt : p.totalDegree < d := by
      simp only [Finset.mem_range] at hnot
      omega
    rw [homogeneousComponent_eq_zero d p hlt, map_zero, map_zero]

end BGG.Center




