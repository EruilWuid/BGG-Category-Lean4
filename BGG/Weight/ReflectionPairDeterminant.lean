import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Coprime.Lemmas

/-! Determinants of matrices whose rows are congruent along fixed-point-free pairs. -/

noncomputable section

namespace BGG.ReflectionPairDeterminant

open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [CommRing R]

/-- Each larger endpoint represents a pair of distinct indices. -/
theorem largerEndpoints_card_double (σ : ι → ι) (hσ : Function.Involutive σ) (hne : ∀ i : ι, σ i ≠ i) :
    2*((Finset.univ : Finset ι).filter (fun i => σ i < i)).card = Fintype.card ι := by
  let S := (Finset.univ : Finset ι).filter (fun i => σ i < i)
  have hmap : S.image σ = Finset.univ \ S := by
    ext i
    rw [Finset.mem_image,Finset.mem_sdiff]
    simp only [Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,rfl⟩
      have hj' := (Finset.mem_filter.mp hj).2
      intro hz
      have hz' := (Finset.mem_filter.mp hz).2
      rw [hσ j] at hz'
      exact (not_lt_of_gt hj') hz'
    · intro hi
      have hnot : ¬ σ i < i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have hlt : i < σ i := lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm (hne i))
      refine ⟨σ i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hσ i⟩
      rw [hσ i]
      exact hlt
  have hc : (Finset.univ \ S).card = S.card := by
    rw [← hmap,Finset.card_image_of_injective _ hσ.injective]
  have he := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [hc,Finset.card_univ] at he
  change 2*S.card = _
  omega

/-- The larger endpoints of the pairs of a fixed-point-free involution account for half the indices. -/
theorem largerEndpoints_card (σ : ι → ι) (hσ : Function.Involutive σ) (hne : ∀ i : ι, σ i ≠ i) :
    ((Finset.univ : Finset ι).filter (fun i => σ i < i)).card = Fintype.card ι/2 := by
  have he := largerEndpoints_card_double σ hσ hne
  omega

/-- If every row is congruent to its paired row modulo `d`, the determinant is divisible
by one factor of `d` for each pair. -/
theorem pow_dvd_det (σ : ι → ι) (hσ : Function.Involutive σ) (hne : ∀ i : ι, σ i ≠ i)
    (d : R) (M : Matrix ι ι R) (hM : ∀ i j, d ∣ M i j - M (σ i) j) :
    d^(Fintype.card ι/2) ∣ M.det := by
  let T : Matrix ι ι R := Matrix.of (fun i j => if σ i < i ∧ j=σ i then 1 else 0)
  let E : Matrix ι ι R := (1-T)*M
  let f (i : ι) := if σ i < i then d else 1
  have hl : (1-T).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hzero : (1 : Matrix ι ι R) i j = 0 := Matrix.one_apply_ne (ne_of_lt hij)
    rw [Matrix.sub_apply,hzero]
    by_cases h : σ i < i
    · have hn : j ≠ σ i := fun e => (lt_asymm hij) (by rwa [e])
      simp [T,hn]
    · simp [T,h]
  have hdiag (i : ι) : (1-T) i i = 1 := by
    rw [Matrix.sub_apply,Matrix.one_apply_eq]
    simp [T,Ne.symm (hne i)]
  have hdet : E.det = M.det := by
    change ((1-T)*M).det = M.det
    rw [Matrix.det_mul,Matrix.det_of_isLowerTriangular _ hl]
    simp [hdiag]
  have hrow (i j : ι) : E i j = M i j - if σ i < i then M (σ i) j else 0 := by
    change (((1-T)*M) i j) = _
    rw [sub_mul,one_mul,Matrix.sub_apply,Matrix.mul_apply]
    by_cases h : σ i < i
    · simp [T,h,Finset.sum_ite_eq']
    · simp [T,h]
  have hdiv (i j : ι) : f i ∣ E i j := by
    by_cases h : σ i < i
    · simpa only [f,hrow,h,ite_true] using hM i j
    · simp [f,h]
  choose F hF using hdiv
  have hE : E = Matrix.diagonal f * Matrix.of F := by
    ext i j
    rw [Matrix.diagonal_mul,Matrix.of_apply]
    exact hF i j
  have hp : ∏ i : ι, f i = d^(Fintype.card ι/2) := by
    change (∏ i : ι, if σ i < i then d else 1) = _
    rw [← Finset.prod_filter,Finset.prod_const,largerEndpoints_card σ hσ hne]
  rw [← hdet,hE,Matrix.det_mul,Matrix.det_diagonal,hp]
  exact dvd_mul_right _ _

end BGG.ReflectionPairDeterminant
