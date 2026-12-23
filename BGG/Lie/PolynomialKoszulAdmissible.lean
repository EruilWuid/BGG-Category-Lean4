import BGG.Lie.PolynomialKoszulActiveContraction

/-! Native polynomial Koszul exactness in each nonzero multidegree, allowing inactive variables. -/
noncomputable section
namespace BGG.PolynomialKoszul
open scoped TensorProduct Classical
open PolynomialKoszulFiber
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Admissibility of this particular column suffices for the native signed slot formula. -/
theorem differential_admissible_column {n q : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ)
    (r : R) (s : DegreeFace n (q+1)) (hα : Admissible α s.val) :
    let S := faceEquivPowersetCard n (q+1) s
    differential b q (faceTensor b α r s) =
      ∑ j : Fin (q+1), let t := (faceEquivPowersetCard n q).symm (eraseSlot S j)
        boundary R n (point R s.val) t.val • faceTensor b α r t := by
  intro S
  unfold faceTensor
  rw [differential_basis]
  apply Finset.sum_congr rfl
  intro j _
  let e := Set.powersetCard.ofFinEmbEquiv.symm S
  let t := (faceEquivPowersetCard n q).symm (eraseSlot S j)
  have hm : e j ∈ support s.val :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).1 ⟨j,rfl⟩
  have hp := X_mul_face_monomial R α s.val (e j) (Finset.mem_filter.mp hm).2 (hα _ (Finset.mem_filter.mp hm).2) r
  rw [mul_comm] at hp
  change (-1:ℤ)^j.val • ((_ * MvPolynomial.X (e j)) ⊗ₜ[R] b.exteriorPower q (eraseSlot S j)) =
    boundary R n (point R s.val) t.val •
      (MvPolynomial.monomial (exponent α (bit t.val)) r ⊗ₜ[R] b.exteriorPower q _)
  rw [hp, show bit t.val = _ from bits_eraseSlot s j,
    show boundary R n (point R s.val) t.val = _ from boundary_point_slot R s j,
    Equiv.apply_symm_apply]
  rw [← Int.cast_smul_eq_zsmul R]
  simp [e, S]
theorem differential_admissible_column_all {n q : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ)
    (r : R) (s : DegreeFace n (q+1)) (hα : Admissible α s.val) :
    differential b q (faceTensor b α r s) =
      ∑ t : DegreeFace n q, boundary R n (point R s.val) t.val • faceTensor b α r t := by
  classical
  let f := fun t : DegreeFace n q => boundary R n (point R s.val) t.val • faceTensor b α r t
  rw [differential_admissible_column b α r s hα]
  change (∑ j, f (slotFace s j)) = ∑ t, f t
  rw [← Finset.sum_image (slotFace_injective s).injOn]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro t _ ht
  have hz : boundary R n (point R s.val) t.val = 0 := by
    by_contra hn
    obtain ⟨j,hj⟩ := slotFace_of_nonzero s t hn
    exact ht (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩)
  simp [f,hz]

/-- Admissible arrays realize the signed coefficient matrix even in the presence of zero exponents. -/
theorem differential_admissible_array {n q : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ)
    (a : DegreeFace n (q+1) → R) (ha : ∀ s, ¬ Admissible α s.val → a s = 0) :
    differential b q (faceArray b α a) = faceArray b α
      (fun t : DegreeFace n q => ∑ s, a s * boundary R n (point R s.val) t.val) := by
  classical
  let D := (differential b q).restrictScalars R
  change D (∑ s, a s • faceTensor b α 1 s) = ∑ t : DegreeFace n q,
    (∑ s, a s * boundary R n (point R s.val) t.val) • faceTensor b α 1 t
  simp only [map_sum,map_smul,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : Admissible α s.val
  · simp only [D,LinearMap.restrictScalars_apply,differential_admissible_column_all b α 1 s hs,
      Finset.smul_sum,smul_smul]
  · simp [ha s hs]

/-- Extending a homogeneous admissible array by zero preserves admissibility. -/
theorem spread_admissible {n q : ℕ} (α : Fin n → ℕ) (a : DegreeFace n q → R)
    (ha : ∀ s, ¬ Admissible α s.val → a s = 0) (s : Face n) (hs : ¬ Admissible α s) :
    spread a s = 0 := by
  by_cases h : degree s = q
  · exact (spread_on a ⟨s,h⟩).trans (ha ⟨s,h⟩ hs)
  · exact spread_off a s h

/-- Realize the admissible Boolean primitive in the same polynomial multidegree. -/
theorem realize_admissible_primitive {n q : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ)
    (i : Fin n) (hi : 0 < α i) (a : DegreeFace n q → R)
    (ha : ∀ s, ¬ Admissible α s.val → a s = 0) (hz : boundary R n (spread a) = 0) :
    ∃ z : DegreeFace n (q+1) → R, (∀ s, ¬ Admissible α s.val → z s = 0) ∧
      differential b q (faceArray b α z) = faceArray b α a := by
  obtain ⟨c,hdeg,hact,hd⟩ := exact_admissible R α i hi (spread a) (spread_off a)
    (spread_admissible α a ha) hz
  let z : DegreeFace n (q+1) → R := fun t => c t.val
  have hza : ∀ s : DegreeFace n (q+1), ¬ Admissible α s.val → z s = 0 := fun s => hact s.val
  have he : spread z = c := by
    funext t
    by_cases ht : degree t = q+1
    · exact spread_on z ⟨t,ht⟩
    · rw [spread_off z t ht,hdeg t ht]
  refine ⟨z,hza,?_⟩
  rw [differential_admissible_array b α z hza]
  apply congrArg (faceArray b α)
  funext t
  exact (boundary_spread z t.val).symm.trans
    ((congrFun ((congrArg (boundary R n) he).trans hd) t.val).trans (spread_on a t))

/-- Native exactness in every positive exterior degree of every nonzero multidegree. -/
theorem admissible_cycle_boundary {n q : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ)
    (i : Fin n) (hi : 0 < α i) (a : DegreeFace n (q+1) → R)
    (hact : ∀ s, ¬ Admissible α s.val → a s = 0) (ha : differential b q (faceArray b α a) = 0) :
    ∃ z : DegreeFace n (q+2) → R, (∀ s, ¬ Admissible α s.val → z s = 0) ∧
      differential b (q+1) (faceArray b α z) = faceArray b α a := by
  apply realize_admissible_primitive b α i hi a hact
  rw [differential_admissible_array b α a hact] at ha
  have he := faceArray_injective (q := q) b α (ha.trans (map_zero _).symm)
  funext t
  by_cases ht : degree t = q
  · exact (boundary_spread a t).trans (congrFun he ⟨t,ht⟩)
  · exact boundary_spread_off a t ht

/-- The exterior-degree-zero fiber is also in the image whenever the multidegree is nonzero. -/
theorem admissible_zero_boundary {n : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ)
    (i : Fin n) (hi : 0 < α i) (a : DegreeFace n 0 → R)
    (hact : ∀ s, ¬ Admissible α s.val → a s = 0) :
    ∃ z : DegreeFace n 1 → R, (∀ s, ¬ Admissible α s.val → z s = 0) ∧
      differential b 0 (faceArray b α z) = faceArray b α a := by
  apply realize_admissible_primitive b α i hi a hact
  funext t
  change boundary R n (spread a) t = 0
  rw [boundary_spread]
  apply Finset.sum_eq_zero
  intro s _
  have hz : boundary R n (point R s.val) t = 0 := by
    by_contra hn
    obtain ⟨j,hj,_⟩ := exists_deletion_of_boundary_point_ne R s.val t hn
    have h := degree_dropBit s.val j hj
    rw [s.property] at h
    omega
  simp [hz]
end BGG.PolynomialKoszul
