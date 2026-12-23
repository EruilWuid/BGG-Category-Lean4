import BGG.Lie.PolynomialKoszulHomogeneous

/-! The coefficient-degree filtration on ordinary polynomial exterior tensors. -/

noncomputable section

namespace BGG.PolynomialKoszul

open scoped TensorProduct

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

local notation "P" => MvPolynomial (Fin n) K
local notation "E[" q "]" => (P ⊗[K] (⋀[K]^q V))

/-- The span of pure tensors whose polynomial coefficient has degree at most `d`. -/
def degreeLevel (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (n q d : ℕ) :
    Submodule K (MvPolynomial (Fin n) K ⊗[K] (⋀[K]^q V)) :=
  Submodule.span K {z | ∃ (p : MvPolynomial (Fin n) K), p.totalDegree ≤ d ∧
    ∃ w : ⋀[K]^q V, p ⊗ₜ[K] w = z}

theorem tmul_mem_degreeLevel (q d : ℕ) {p : P} (hp : p.totalDegree ≤ d) (w : ⋀[K]^q V) :
    p ⊗ₜ[K] w ∈ degreeLevel K V n q d := Submodule.subset_span ⟨p,hp,w,rfl⟩

theorem degreeLevel_mono (q : ℕ) : Monotone (degreeLevel K V n q) := by
  intro d e hde
  apply Submodule.span_mono
  rintro _ ⟨p,hp,w,rfl⟩
  exact ⟨p,hp.trans hde,w,rfl⟩

theorem exists_mem_degreeLevel (q : ℕ) (z : E[q]) : ∃ d, z ∈ degreeLevel K V n q d := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | tmul p w => exact ⟨p.totalDegree,tmul_mem_degreeLevel q _ le_rfl w⟩
  | add z w hz hw =>
    obtain ⟨d,hd⟩ := hz
    obtain ⟨e,he⟩ := hw
    exact ⟨max d e,Submodule.add_mem _ (degreeLevel_mono q (le_max_left _ _) hd)
      (degreeLevel_mono q (le_max_right _ _) he)⟩

theorem coefficientComponent_mem_degreeLevel (q d : ℕ) (z : E[q]) :
    coefficientComponent K V n q d z ∈ degreeLevel K V n q d := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul p w =>
    change MvPolynomial.homogeneousComponent d p ⊗ₜ[K] w ∈ degreeLevel K V n q d
    exact tmul_mem_degreeLevel q d (MvPolynomial.homogeneousComponent_isHomogeneous d p).totalDegree_le w
  | add z w hz hw => rw [map_add]; exact Submodule.add_mem _ hz hw

theorem coefficientComponent_eq_zero_of_degreeLevel (q d e : ℕ) {z : E[q]}
    (hz : z ∈ degreeLevel K V n q d) (hde : d < e) :
    coefficientComponent K V n q e z = 0 := by
  apply LinearMap.mem_ker.mp
  refine (Submodule.span_le.mpr ?_) hz
  rintro _ ⟨p,hp,w,rfl⟩
  apply LinearMap.mem_ker.mpr
  change MvPolynomial.homogeneousComponent e p ⊗ₜ[K] w = 0
  rw [MvPolynomial.homogeneousComponent_eq_zero e p (hp.trans_lt hde),TensorProduct.zero_tmul]

/-- Every bounded chain is the finite sum of its coefficient components. -/
theorem sum_coefficientComponent_of_degreeLevel (q d : ℕ) (z : E[q])
    (hz : z ∈ degreeLevel K V n q d) :
    ∑ i ∈ Finset.range (d+1), coefficientComponent K V n q i z = z := by
  let f : E[q] →ₗ[K] E[q] := ∑ i ∈ Finset.range (d+1), coefficientComponent K V n q i
  suffices degreeLevel K V n q d ≤ (f - LinearMap.id).ker by
    have h := sub_eq_zero.mp (LinearMap.mem_ker.mp (this hz))
    simpa only [f,LinearMap.sum_apply,LinearMap.id_apply] using h
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,w,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply sub_eq_zero.mpr
  simp only [f,LinearMap.sum_apply,coefficientComponent,TensorProduct.map_tmul,LinearMap.id_apply,
    ← TensorProduct.sum_tmul]
  have hsum : ∑ i ∈ Finset.range (d+1), MvPolynomial.homogeneousComponent i p = p := by
    calc
      _ = ∑ i ∈ Finset.range (p.totalDegree+1), MvPolynomial.homogeneousComponent i p := by
        symm
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp))
        intro i _ hi
        exact MvPolynomial.homogeneousComponent_eq_zero i p (by simpa using hi)
      _ = p := MvPolynomial.sum_homogeneousComponent p
  rw [hsum]

theorem degreeLevel_lower_of_component_zero (q d : ℕ) {z : E[q]}
    (hz : z ∈ degreeLevel K V n q (d+1)) (hc : coefficientComponent K V n q (d+1) z = 0) :
    z ∈ degreeLevel K V n q d := by
  have hsum := sum_coefficientComponent_of_degreeLevel q (d+1) z hz
  rw [Finset.sum_range_succ,hc,add_zero] at hsum
  rw [← hsum]
  apply Submodule.sum_mem
  intro i hi
  exact degreeLevel_mono q (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    (coefficientComponent_mem_degreeLevel q i z)

theorem eq_zero_of_degreeLevel_zero_of_component_zero (q : ℕ) {z : E[q]}
    (hz : z ∈ degreeLevel K V n q 0) (hc : coefficientComponent K V n q 0 z = 0) : z = 0 := by
  simpa [hc] using (sum_coefficientComponent_of_degreeLevel q 0 z hz).symm

end BGG.PolynomialKoszul
