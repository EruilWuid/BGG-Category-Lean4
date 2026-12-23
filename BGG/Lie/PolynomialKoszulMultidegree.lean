import BGG.Lie.PolynomialKoszulAdmissible
import Mathlib.RingTheory.MvPolynomial.Basic

noncomputable section
namespace BGG.PolynomialKoszul
open scoped TensorProduct Classical
open Module PolynomialKoszulFiber
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The actual monomial times exterior basis for a polynomial Koszul chain group. -/
def chainBasis {n : ℕ} (b : Basis (Fin n) R M) (q : ℕ) :=
  (MvPolynomial.basisMonomials (Fin n) R).tensorProduct (b.exteriorPower q)

abbrev ChainIndex (n q : ℕ) := (Fin n →₀ ℕ) × Set.powersetCard (Fin n) q

theorem chainBasis_apply {n q : ℕ} (b : Basis (Fin n) R M) (k : ChainIndex n q) :
    chainBasis b q k = MvPolynomial.monomial k.1 1 ⊗ₜ[R] b.exteriorPower q k.2 := by
  rw [chainBasis,Basis.tensorProduct_apply',MvPolynomial.coe_basisMonomials]

/-- Total multidegree adds one to each variable present in the exterior basis index. -/
def totalTag {n q : ℕ} (k : ChainIndex n q) (i : Fin n) : ℕ :=
  k.1 i + if i ∈ k.2.val then 1 else 0

/-- Index of a monomial-wedge after deleting a native slot. -/
def nextIndex {n q : ℕ} (k : ChainIndex n (q+1)) (j : Fin (q+1)) : ChainIndex n q :=
  (k.1 + Finsupp.single (Set.powersetCard.ofFinEmbEquiv.symm k.2 j) 1, eraseSlot k.2 j)

theorem totalTag_next {n q : ℕ} (k : ChainIndex n (q+1)) (j : Fin (q+1)) :
    totalTag (nextIndex k j) = totalTag k := by
  classical
  let e := Set.powersetCard.ofFinEmbEquiv.symm k.2
  funext i
  have he : e j ∈ k.2.val := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem k.2 _).1 ⟨j,rfl⟩
  have hm : i ∈ (eraseSlot k.2 j).val ↔ i ∈ k.2.val ∧ i ≠ e j := mem_eraseSlot k.2 j i
  change (k.1 + Finsupp.single (e j) 1 : Fin n →₀ ℕ) i + (if i ∈ (eraseSlot k.2 j).val then 1 else 0) =
    k.1 i + (if i ∈ k.2.val then 1 else 0)
  by_cases h : i = e j
  · subst i; simp [hm,he]
  · simp [hm,h,Finsupp.single_eq_of_ne h]

theorem differential_chainBasis {n q : ℕ} (b : Basis (Fin n) R M) (k : ChainIndex n (q+1)) :
    differential b q (chainBasis b (q+1) k) =
      ∑ j : Fin (q+1), (-1 : ℤ)^j.val • chainBasis b q (nextIndex k j) := by
  rw [chainBasis_apply,differential_basis]
  apply Finset.sum_congr rfl
  intro j _
  simp only [chainBasis_apply,nextIndex,MvPolynomial.monomial_add_single,pow_one]

/-- Coordinate projection onto the span of basis terms of one total multidegree. -/
def project {n : ℕ} (b : Basis (Fin n) R M) (q : ℕ) (α : Fin n → ℕ) :=
  (chainBasis b q).constr R (fun k => if totalTag k = α then chainBasis b q k else 0)

@[simp] theorem project_basis {n q : ℕ} (b : Basis (Fin n) R M) (α : Fin n → ℕ)
    (k : ChainIndex n q) : project b q α (chainBasis b q k) =
      if totalTag k = α then chainBasis b q k else 0 := (chainBasis b q).constr_basis R _ _

/-- The native differential commutes with each total-multidegree projection on every chain. -/
theorem differential_project {n q : ℕ} (b : Basis (Fin n) R M) (α : Fin n → ℕ)
    (x : MvPolynomial (Fin n) R ⊗[R] (⋀[R]^(q+1) M)) :
    differential b q (project b (q+1) α x) = project b q α (differential b q x) := by
  let D := (differential b q).restrictScalars R
  have he : D.comp (project b (q+1) α) = (project b q α).comp D := by
    apply (chainBasis b (q+1)).ext
    intro k
    simp only [LinearMap.comp_apply,D,LinearMap.restrictScalars_apply,project_basis,
      differential_chainBasis,map_sum,map_zsmul,totalTag_next]
    by_cases h : totalTag k = α <;> simp [h,differential_chainBasis]
  exact LinearMap.congr_fun he x

/-- The finitely many multidegrees present in the actual monomial-wedge expansion. -/
def tags {n : ℕ} (b : Basis (Fin n) R M) (q : ℕ)
    (x : MvPolynomial (Fin n) R ⊗[R] (⋀[R]^q M)) : Finset (Fin n → ℕ) :=
  ((chainBasis b q).repr x).support.image totalTag

theorem sum_project {n : ℕ} (b : Basis (Fin n) R M) (q : ℕ)
    (x : MvPolynomial (Fin n) R ⊗[R] (⋀[R]^q M)) :
    ∑ α ∈ tags b q x, project b q α x = x := by
  classical
  let B := chainBasis b q
  have hx : (∑ k ∈ (B.repr x).support, B.repr x k • B k) = x := B.linearCombination_repr x
  calc
    _ = ∑ α ∈ tags b q x, ∑ k ∈ (B.repr x).support, B.repr x k • project b q α (B k) := by
      apply Finset.sum_congr rfl
      intro α _
      conv_lhs => rw [← hx]
      simp
    _ = ∑ k ∈ (B.repr x).support, ∑ α ∈ tags b q x, B.repr x k • project b q α (B k) :=
      Finset.sum_comm
    _ = _ := by
      refine Eq.trans ?_ hx
      apply Finset.sum_congr rfl
      intro k hk
      have hm : totalTag k ∈ tags b q x := Finset.mem_image.mpr ⟨k,hk,rfl⟩
      rw [Finset.sum_eq_single (totalTag k)]
      · simp [B]
      · intro α _ hα; simp [B,Ne.symm hα]
      · exact fun h => (h hm).elim

/-- Lift one monomial-wedge index to its array face; its polynomial exponent is the complementary one. -/
theorem chainBasis_faceTensor {n q : ℕ} (b : Basis (Fin n) R M) (k : ChainIndex n q) :
    chainBasis b q k = faceTensor b (totalTag k) 1 ((faceEquivPowersetCard n q).symm k.2) := by
  classical
  let t := (faceEquivPowersetCard n q).symm k.2
  have hb : bit t.val = fun i => decide (i ∈ k.2.val) := bit_ofBits n _
  have he : exponent (totalTag k) (bit t.val) = k.1 := by
    ext i
    by_cases hm : i ∈ k.2.val <;> simp [exponent,totalTag,hb,hm]
  rw [chainBasis_apply]
  change _ = MvPolynomial.monomial (exponent (totalTag k) (bit t.val)) 1 ⊗ₜ[R]
    b.exteriorPower q (faceEquivPowersetCard n q t)
  rw [he, show faceEquivPowersetCard n q t = k.2 from Equiv.apply_symm_apply _ _]

theorem tag_admissible {n q : ℕ} (k : ChainIndex n q) :
    Admissible (totalTag k) ((faceEquivPowersetCard n q).symm k.2).val := by
  intro i hi
  change bit (ofBits n (fun j => decide (j ∈ k.2.val))) i = true at hi
  rw [bit_ofBits] at hi
  have hm := of_decide_eq_true hi
  simp [totalTag,hm]

/-- Coefficient array of a projected chain, formed by reading only matching basis terms. -/
def projectedArray {n : ℕ} (b : Basis (Fin n) R M) (q : ℕ) (α : Fin n → ℕ) :
    (MvPolynomial (Fin n) R ⊗[R] (⋀[R]^q M)) →ₗ[R] (DegreeFace n q → R) :=
  (chainBasis b q).constr R fun k t =>
    if totalTag k = α ∧ (faceEquivPowersetCard n q).symm k.2 = t then 1 else 0

theorem projectedArray_admissible {n q : ℕ} (b : Basis (Fin n) R M) (α : Fin n → ℕ)
    (x : MvPolynomial (Fin n) R ⊗[R] (⋀[R]^q M)) (t : DegreeFace n q)
    (ht : ¬ Admissible α t.val) : projectedArray b q α x t = 0 := by
  classical
  simp only [projectedArray,Basis.constr_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro k _
  have hn : ¬ (totalTag k = α ∧ (faceEquivPowersetCard n q).symm k.2 = t) := by
    rintro ⟨rfl,rfl⟩
    exact ht (tag_admissible k)
  simp [hn]

theorem project_eq_faceArray {n q : ℕ} (b : Basis (Fin n) R M) (α : Fin n → ℕ)
    (x : MvPolynomial (Fin n) R ⊗[R] (⋀[R]^q M)) :
    project b q α x = faceArray b α (projectedArray b q α x) := by
  classical
  have he : project b q α = (faceArray b α).comp (projectedArray b q α) := by
    apply (chainBasis b q).ext
    intro k
    simp only [LinearMap.comp_apply,project_basis,projectedArray,Basis.constr_basis]
    by_cases h : totalTag k = α
    · subst α
      rw [if_pos rfl,chainBasis_faceTensor]
      simp [faceArray, smul_ite,ite_smul]
    · simp [h,faceArray]
  exact LinearMap.congr_fun he x

/-- A chain in positive exterior degree can only contain nonzero total multidegrees. -/
theorem exists_active_of_tag {n q : ℕ} (b : Basis (Fin n) R M)
    (x : MvPolynomial (Fin n) R ⊗[R] (⋀[R]^(q+1) M)) {α : Fin n → ℕ}
    (h : α ∈ tags b (q+1) x) : ∃ i, 0 < α i := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
  let i := Set.powersetCard.ofFinEmbEquiv.symm k.2 0
  have hm : i ∈ k.2.val := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem k.2 _).1 ⟨0,rfl⟩
  exact ⟨i, by simp [totalTag,hm]⟩

/-- Exactness of the actual polynomial-linear Koszul differential in all positive exterior degrees. -/
theorem cycle_is_boundary {n q : ℕ} (b : Basis (Fin n) R M)
    (x : MvPolynomial (Fin n) R ⊗[R] (⋀[R]^(q+1) M)) (hx : differential b q x = 0) :
    ∃ y, differential b (q+1) y = x := by
  classical
  have component (α : Fin n → ℕ) (hα : α ∈ tags b (q+1) x) :
      ∃ y, differential b (q+1) y = project b (q+1) α x := by
    obtain ⟨i,hi⟩ := exists_active_of_tag b x hα
    have hz : differential b q (project b (q+1) α x) = 0 := by
      rw [differential_project,hx,map_zero]
    rw [project_eq_faceArray] at hz ⊢
    obtain ⟨z,_,hz'⟩ := admissible_cycle_boundary b α i hi _
      (projectedArray_admissible b α x) hz
    exact ⟨_,hz'⟩
  let T := tags b (q+1) x
  let y (α : Fin n → ℕ) := if h : α ∈ T then (component α h).choose else 0
  refine ⟨∑ α ∈ T, y α, ?_⟩
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) (sum_project b (q+1) x)
  intro α hα
  simpa only [y,dif_pos hα] using (component α hα).choose_spec
end BGG.PolynomialKoszul
