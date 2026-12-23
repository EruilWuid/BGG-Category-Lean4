import BGG.Weight.GradedPolynomialCoordinates

/-! Record derivatives modulo positive-degree coefficients. An entry
of this vector can only occur in basis degree one less than the input.
At the matching degree its entire coefficient is a scalar. -/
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


def origin : (P) →ₐ[K] K := MvPolynomial.aeval (fun _ : σ => (0:K))

theorem origin_eq (p : P) : origin p = p.coeff 0 := by
  rw [origin,MvPolynomial.aeval_zero',Algebra.algebraMap_self_apply,constantCoeff_eq]

theorem scalar_of_degree_zero {p : P} (hp : p.IsHomogeneous 0) : p = C (origin p) := by
  rw [origin_eq,← homogeneousComponent_zero,homogeneousComponent_eq_self hp]

theorem origin_positive {p : P} {n : ℕ} (hp : p.IsHomogeneous n) (hn : 0 < n) :
    origin p = 0 := by
  rw [origin_eq]
  exact hp.coeff_eq_zero (by simp [Finsupp.degree,Ne.symm hn.ne'])

def gradient : (P) →ₗ[K] (σ × ι → K) :=
  LinearMap.pi fun t => origin.toLinearMap.comp
    ((coefficient E t.2).comp (pderiv t.1).toLinearMap)

theorem gradient_apply (p : P) (j : σ) (i : ι) :
    gradient E p (j,i) = origin (coefficient E i (pderiv j p)) := rfl

variable [Fintype ι]

theorem gradient_support {p : P} {n : ℕ} (hp : p.IsHomogeneous n) (hn : 0 < n)
    (j : σ) (i : ι) (hi : E.degree i + 1 ≠ n) : gradient E p (j,i) = 0 := by
  rw [gradient_apply]
  obtain ⟨hdeg,hbound⟩ := coefficient_grade E (hp.pderiv (i:=j)) i
  by_cases h : coefficient E i (pderiv j p) = 0
  · rw [h,map_zero]
  · have := hbound h
    exact origin_positive hdeg (by omega)

theorem coefficient_matching {p : P} {n : ℕ} (hp : p.IsHomogeneous n)
    (j : σ) (i : ι) (hi : n ≤ E.degree i + 1) :
    coefficient E i (pderiv j p) = C (gradient E p (j,i)) := by
  have hdeg := (coefficient_grade E (hp.pderiv (i:=j)) i).1
  rw [show n - 1 - E.degree i = 0 by omega] at hdeg
  exact scalar_of_degree_zero hdeg

theorem gradient_kernel_drop {p : P} {n : ℕ} (hp : p.IsHomogeneous n)
    (hg : gradient E p = 0) (j : σ) (i : ι)
    (hc : coefficient E i (pderiv j p) ≠ 0) : 1 + E.degree i < n := by
  by_contra hn
  have h := coefficient_matching E hp j i (by omega)
  rw [hg,Pi.zero_apply,map_zero] at h
  exact hc h

end BGG.GradedPolynomialExtension
