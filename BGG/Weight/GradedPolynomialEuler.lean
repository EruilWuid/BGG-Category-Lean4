import BGG.Weight.GradedPolynomialGradient

/-! If all gradient coordinates vanish at the origin, Euler's identity
expresses a homogeneous invariant in terms of lower-degree invariants.
The projection onto the unit basis vector is invariant-linear. -/
set_option Elab.async false
noncomputable section
namespace BGG.GradedPolynomialExtension
open Module MvPolynomial
open scoped Classical
variable {K σ ι : Type*} [Field K] {A : Subalgebra K (MvPolynomial σ K)}
local notation "P" => MvPolynomial σ K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable (E : Data A ι)

variable [Fintype ι]

theorem euler_term (p : P) (j : σ) :
    coefficient E E.first (X j * pderiv j p) =
      ∑ i, coefficient E i (pderiv j p) * coefficient E E.first (X j * E.basis i) := by
  have he := congrArg (fun q => coefficient E E.first (X j * q)) (expand E (pderiv j p))
  rw [← he,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm]
  exact coefficient_factor E E.first ⟨_,coefficient_mem E i (pderiv j p)⟩ _

theorem euler_term_mem (T : Subalgebra K (P)) {n : ℕ}
    (hl : ∀ m < n, ∀ q : P, q ∈ A → q.IsHomogeneous m → q ∈ T)
    {p : P} (hp : p.IsHomogeneous n) (hg : gradient E p = 0) (j : σ) :
    coefficient E E.first (X j * pderiv j p) ∈ T := by
  rw [euler_term]
  apply T.sum_mem
  intro i _
  by_cases he : coefficient E i (pderiv j p) = 0
  · rw [he,zero_mul];exact T.zero_mem
  have hi := gradient_kernel_drop E hp hg j i he
  apply T.mul_mem
  · exact hl (n-1-E.degree i) (by omega) _ (coefficient_mem E _ _)
      (coefficient_grade E hp.pderiv i).1
  · have hh := (isHomogeneous_X (R:=K) j).mul (E.homogeneous i)
    have ht := (coefficient_grade E hh E.first).1
    rw [E.first_degree,Nat.sub_zero] at ht
    exact hl _ hi _ (coefficient_mem E _ _) ht

variable [Fintype σ] [CharZero K]

theorem gradient_kernel_mem (T : Subalgebra K (P)) {n : ℕ} (hn : 0 < n)
    (hl : ∀ m < n, ∀ q : P, q ∈ A → q.IsHomogeneous m → q ∈ T)
    {p : P} (ha : p ∈ A) (hp : p.IsHomogeneous n) (hg : gradient E p = 0) :
    p ∈ T := by
  have he := congrArg (coefficient E E.first) hp.sum_X_mul_pderiv
  rw [map_sum,map_nsmul,coefficient_first E p ha,← Nat.cast_smul_eq_nsmul K] at he
  apply (T.toSubmodule.smul_mem_iff (Nat.cast_ne_zero.mpr hn.ne' : (n:K) ≠ 0)).mp
  rw [← he]
  exact T.sum_mem fun j _ => euler_term_mem E T hl hp hg j

end BGG.GradedPolynomialExtension
