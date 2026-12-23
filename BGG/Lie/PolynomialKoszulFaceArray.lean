import BGG.Lie.PolynomialKoszulDifferential
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section
namespace BGG.PolynomialKoszul
open scoped TensorProduct Classical
open PolynomialKoszulFiber
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
abbrev DegreeFace (n q : ℕ) := {s : Face n // degree s = q}

noncomputable instance degreeFaceFintype (n q : ℕ) : Fintype (DegreeFace n q) :=
  Fintype.ofEquiv _ (faceEquivPowersetCard n q).symm

/-- A native exterior slot determines its unique deleted face. -/
def slotFace {n q : ℕ} (s : DegreeFace n (q+1)) (j : Fin (q+1)) : DegreeFace n q :=
  (faceEquivPowersetCard n q).symm (eraseSlot (faceEquivPowersetCard n (q+1) s) j)

theorem slotFace_injective {n q : ℕ} (s : DegreeFace n (q+1)) : Function.Injective (slotFace s) := by
  intro i j hij
  let S := faceEquivPowersetCard n (q+1) s
  let e := Set.powersetCard.ofFinEmbEquiv.symm S
  have he : eraseSlot S i = eraseSlot S j := (faceEquivPowersetCard n q).symm.injective hij
  by_contra hn
  have hmem : e i ∈ eraseSlot S j := (mem_eraseSlot S j _).2
    ⟨(Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).1 ⟨i,rfl⟩,
      fun h => hn (e.injective h)⟩
  rw [← he] at hmem
  exact ((mem_eraseSlot S i _).1 hmem).2 rfl

theorem slotFace_of_nonzero {n q : ℕ} (s : DegreeFace n (q+1)) (t : DegreeFace n q)
    (hn : boundary R n (point R s.val) t.val ≠ 0) : ∃ j, slotFace s j = t := by
  obtain ⟨i,hi,hdel⟩ := exists_deletion_of_boundary_point_ne R s.val t.val hn
  let S := faceEquivPowersetCard n (q+1) s
  have hm : i ∈ support s.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  obtain ⟨j,hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S i).2 hm
  refine ⟨j, Subtype.ext ?_⟩
  have hb := bits_eraseSlot s j
  change bit (slotFace s j).val = Function.update (bit s.val) (Set.powersetCard.ofFinEmbEquiv.symm S j) false at hb
  rw [hj, ← bit_dropBit, hdel] at hb
  simpa only [ofBits_bit] using congrArg (ofBits n) hb

/-- Each polynomial-wedge column is the sum over all output faces, including its zero rows. -/
theorem differential_faceTensor_all {n q : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ)
    (hα : ∀ i, 0 < α i) (r : R) (s : DegreeFace n (q+1)) :
    differential b q (faceTensor b α r s) =
      ∑ t : DegreeFace n q, boundary R n (point R s.val) t.val • faceTensor b α r t := by
  classical
  let f := fun t : DegreeFace n q => boundary R n (point R s.val) t.val • faceTensor b α r t
  rw [differential_faceTensor b α hα r s]
  change (∑ j, f (slotFace s j)) = ∑ t, f t
  rw [← Finset.sum_image (slotFace_injective s).injOn]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro t _ ht
  have hz : boundary R n (point R s.val) t.val = 0 := by
    by_contra hn
    obtain ⟨j,hj⟩ := slotFace_of_nonzero s t hn
    exact ht (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩)
  simp [f,hz]

/-- Realization of one multidegree by its coefficient array in the native tensor module. -/
def faceArray {n q : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ) :
    (DegreeFace n q → R) →ₗ[R] MvPolynomial (Fin n) R ⊗[R] (⋀[R]^q M) where
  toFun a := ∑ s, a s • faceTensor b α 1 s
  map_add' a c := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum, smul_smul]

/-- The real differential acts on arbitrary arrays by the full signed incidence matrix. -/
theorem differential_faceArray {n q : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ)
    (hα : ∀ i, 0 < α i) (a : DegreeFace n (q+1) → R) :
    differential b q (faceArray b α a) = faceArray b α
      (fun t : DegreeFace n q => ∑ s, a s * boundary R n (point R s.val) t.val) := by
  let D := (differential b q).restrictScalars R
  change D (∑ s, a s • faceTensor b α 1 s) = ∑ t : DegreeFace n q,
    (∑ s, a s * boundary R n (point R s.val) t.val) • faceTensor b α 1 t
  simp only [map_sum, map_smul, Finset.sum_smul]
  simp only [D, LinearMap.restrictScalars_apply, differential_faceTensor_all b α hα,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

/-- Recover an array entry by taking an exterior basis coordinate followed by monomial extraction. -/
def readFace {n q : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ) (s : DegreeFace n q) :
    (MvPolynomial (Fin n) R ⊗[R] (⋀[R]^q M)) →ₗ[R] R :=
  (MvPolynomial.lcoeff R (exponent α (bit s.val))).comp
    ((((b.exteriorPower q).baseChange (MvPolynomial (Fin n) R)).coord
      (faceEquivPowersetCard n q s)).restrictScalars R)

theorem readFace_tensor {n q : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ)
    (s t : DegreeFace n q) :
    readFace b α s (faceTensor b α 1 t) = if s = t then 1 else 0 := by
  classical
  by_cases h : s = t
  · subst t
    simp [readFace,faceTensor, Module.Basis.coord_apply,MvPolynomial.coeff_monomial]
  · have hn := (faceEquivPowersetCard n q).injective.ne h
    simp [readFace,faceTensor,Module.Basis.coord_apply,Module.Basis.repr_self_apply,
      h,hn,Ne.symm hn]

theorem readFace_array {n q : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ)
    (a : DegreeFace n q → R) (s : DegreeFace n q) :
    readFace b α s (faceArray b α a) = a s := by
  change readFace b α s (∑ t, a t • faceTensor b α 1 t) = _
  simp [map_sum,readFace_tensor,smul_eq_mul, mul_ite]

theorem faceArray_injective {n q : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ) :
    Function.Injective (faceArray (q := q) b α) := by
  intro a c h
  funext s
  simpa only [readFace_array] using congrArg (readFace b α s) h

/-- Extend a homogeneous array by zero to the full Boolean face module. -/
def spread {n q : ℕ} (a : DegreeFace n q → R) : Face n → R :=
  ∑ s, a s • point R s.val

theorem spread_on {n q : ℕ} (a : DegreeFace n q → R) (s : DegreeFace n q) :
    spread a s.val = a s := by
  classical
  change (∑ t : DegreeFace n q, a t • point R t.val) s.val = _
  rw [Finset.sum_apply,Finset.sum_eq_single s]
  · simp [point]
  · intro t _ ht
    have hn : s.val ≠ t.val := fun h => ht (Subtype.ext h.symm)
    simp [point, hn]
  · simp

theorem spread_off {n q : ℕ} (a : DegreeFace n q → R) (s : Face n) (hs : degree s ≠ q) :
    spread a s = 0 := by
  unfold spread
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro t _
  have hn : s ≠ t.val := fun h => hs (h ▸ t.property)
  simp [point, hn]

theorem boundary_spread {n q : ℕ} (a : DegreeFace n q → R) (t : Face n) :
    boundary R n (spread a) t = ∑ s, a s * boundary R n (point R s.val) t := by
  simp [spread,map_sum,Finset.sum_apply,smul_eq_mul]

theorem degree_dropBit {n : ℕ} (s : Face n) (i : Fin n) (hi : bit s i = true) :
    degree (dropBit s i) + 1 = degree s := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨b,t⟩ := s
    refine Fin.cases (motive := fun i => bit (b,t) i = true →
      degree (dropBit (b,t) i) + 1 = degree (n := n+1) (b,t)) ?_ ?_ i hi
    · intro h; change b = true at h; subst b; rfl
    · intro j hj
      have h := ih t j hj
      cases b <;> simp [dropBit,degree] <;> omega

theorem boundary_spread_off {n q : ℕ} (a : DegreeFace n (q+1) → R) (t : Face n)
    (ht : degree t ≠ q) : boundary R n (spread a) t = 0 := by
  rw [boundary_spread]
  apply Finset.sum_eq_zero
  intro s _
  have hz : boundary R n (point R s.val) t = 0 := by
    by_contra hn
    obtain ⟨i,hi,he⟩ := exists_deletion_of_boundary_point_ne R s.val t hn
    have h := degree_dropBit s.val i hi
    rw [he,s.property] at h
    exact ht (by omega)
  simp [hz]

/-- In strictly positive multidegree each positive exterior-degree cycle in the realized fiber
has a primitive in the same realized multidegree, over an arbitrary commutative ring. -/
theorem homogeneous_cycle_boundary {n q : ℕ} (b : Module.Basis (Fin (n+1)) R M)
    (α : Fin (n+1) → ℕ) (hα : ∀ i, 0 < α i) (a : DegreeFace (n+1) (q+1) → R)
    (ha : differential b q (faceArray b α a) = 0) :
    ∃ c : DegreeFace (n+1) (q+2) → R,
      differential b (q+1) (faceArray b α c) = faceArray b α a := by
  classical
  rw [differential_faceArray b α hα] at ha
  have harray := faceArray_injective (q := q) b α (ha.trans (map_zero _).symm)
  have hcycle : boundary R (n+1) (spread a) = 0 := by
    funext t
    by_cases ht : degree t = q
    · exact (boundary_spread a t).trans (congrFun harray ⟨t,ht⟩)
    · exact boundary_spread_off a t ht
  obtain ⟨c,hc,hd⟩ := exact_in_degree R n (q+1) (spread a) (spread_off a) hcycle
  let z : DegreeFace (n+1) (q+2) → R := fun t => c t.val
  have he : spread z = c := by
    funext t
    by_cases ht : degree t = q+2
    · exact spread_on z ⟨t,ht⟩
    · rw [spread_off z t ht,hc t ht]
  refine ⟨z, ?_⟩
  rw [differential_faceArray b α hα]
  apply congrArg (faceArray b α)
  funext s
  exact (boundary_spread z s.val).symm.trans
    ((congrFun ((congrArg (boundary R (n+1)) he).trans hd) s.val).trans (spread_on a s))
end BGG.PolynomialKoszul
