import BGG.Lie.PolynomialKoszulFiber
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Algebra.BigOperators.Fin

/-! Native fixed-degree exterior bases and monomial slots for polynomial Koszul fibers. -/
noncomputable section
namespace BGG.PolynomialKoszulFiber
open scoped TensorProduct

/-- Recover a face from its ordered Boolean coordinates. -/
def ofBits : (n : ℕ) → (Fin n → Bool) → Face n
  | 0, _ => ()
  | n+1, f => (f 0, ofBits n (fun i => f i.succ))

theorem bit_ofBits (n : ℕ) (f : Fin n → Bool) : bit (ofBits n f) = f := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (fun k => f k.succ)) j

theorem ofBits_bit (n : ℕ) (s : Face n) : ofBits n (bit s) = s := by
  induction n with
  | zero => cases s; rfl
  | succ n ih =>
    obtain ⟨i,t⟩ := s
    change (i, ofBits n (bit t)) = (i,t)
    rw [ih]

/-- The occupied coordinate set. -/
def support {n : ℕ} (s : Face n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => bit s i = true)

theorem card_support {n : ℕ} (s : Face n) : (support s).card = degree s := by
  have count (m : ℕ) (t : Face m) :
      (∑ i : Fin m, if bit t i = true then 1 else 0 : ℕ) = degree t := by
    induction m with
    | zero => cases t; simp [degree]
    | succ m ih =>
      obtain ⟨b,v⟩ := t
      rw [Fin.sum_univ_succ]
      cases b <;> simp [bit, degree, Nat.add_comm] <;> exact ih v
  simpa only [Finset.sum_boole, Nat.cast_id, support] using count n s

/-- Identification of the homogeneous face indices with mathlib's native exterior basis indices. -/
def faceEquivPowersetCard (n q : ℕ) :
    {s : Face n // degree s = q} ≃ Set.powersetCard (Fin n) q where
  toFun s := ⟨support s.val, (card_support s.val).trans s.property⟩
  invFun S := by
    let t := ofBits n (fun i => decide (i ∈ S.val))
    have ht : support t = S.val := by ext i; simp [support, t, bit_ofBits]
    exact ⟨t, (card_support t).symm.trans (by rw [ht]; exact S.property)⟩
  left_inv s := by
    apply Subtype.ext
    change ofBits n (fun i => decide (i ∈ support s.val)) = s.val
    refine Eq.trans ?_ (ofBits_bit n s.val)
    apply congrArg (ofBits n)
    funext i
    simp [support, bit_ofBits]
  right_inv S := by
    apply Subtype.ext
    ext i
    simp [support, bit_ofBits]

/-- Removing a slot in the increasing enumeration gives its actual fixed-cardinality index. -/
def eraseSlot {I : Type*} [LinearOrder I] {q : ℕ} (S : Set.powersetCard I (q+1))
    (j : Fin (q+1)) : Set.powersetCard I q :=
  Set.powersetCard.ofFinEmbEquiv
    (j.succAboveOrderEmb.trans (Set.powersetCard.ofFinEmbEquiv.symm S))

theorem mem_eraseSlot {I : Type*} [LinearOrder I] {q : ℕ} (S : Set.powersetCard I (q+1))
    (j : Fin (q+1)) (a : I) :
    a ∈ eraseSlot S j ↔ a ∈ S ∧ a ≠ Set.powersetCard.ofFinEmbEquiv.symm S j := by
  let e := Set.powersetCard.ofFinEmbEquiv.symm S
  rw [eraseSlot, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
    ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S a]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨⟨j.succAbove k, rfl⟩, fun h => Fin.succAbove_ne j k (e.injective h)⟩
  · rintro ⟨⟨k,rfl⟩, hn⟩
    obtain ⟨u,hu⟩ := Fin.exists_succAbove_eq (fun h : k = j => hn (congrArg e h))
    exact ⟨u, congrArg e hu⟩

/-- The exterior factor of a deleted ordered wedge is exactly the corresponding native basis vector. -/
theorem wedge_removeNth_basis {I R M : Type*} [LinearOrder I] [CommRing R] [AddCommGroup M]
    [Module R M] (b : Module.Basis I R M) {q : ℕ} (S : Set.powersetCard I (q+1))
    (j : Fin (q+1)) :
    exteriorPower.ιMulti R q (j.removeNth (fun k => b (Set.powersetCard.ofFinEmbEquiv.symm S k))) =
      b.exteriorPower q (eraseSlot S j) := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, eraseSlot, Equiv.symm_apply_apply]
  rfl

/-- Bitwise description of one deletion in the native exterior basis. -/
theorem bits_eraseSlot {n q : ℕ} (s : {s : Face n // degree s = q+1}) (j : Fin (q+1)) :
    let S := faceEquivPowersetCard n (q+1) s
    bit ((faceEquivPowersetCard n q).symm (eraseSlot S j)).val =
      Function.update (bit s.val) (Set.powersetCard.ofFinEmbEquiv.symm S j) false := by
  intro S
  change bit (ofBits n (fun i => decide (i ∈ (eraseSlot S j).val))) = _
  rw [bit_ofBits]
  funext i
  by_cases hi : i = Set.powersetCard.ofFinEmbEquiv.symm S j
  · subst i
    have hn : Set.powersetCard.ofFinEmbEquiv.symm S j ∉ (eraseSlot S j).val := fun h => ((mem_eraseSlot S j _).1 h).2 rfl
    simp [hn]
  · rw [Function.update_of_ne hi]
    have hm : i ∈ (eraseSlot S j).val ↔ bit s.val i = true := by
      change i ∈ eraseSlot S j ↔ _
      rw [mem_eraseSlot, and_iff_left hi]
      change i ∈ support s.val ↔ _
      simp [support]
    simp [hm]


/-- On an actual exterior basis slot, polynomial multiplication and wedge deletion land in the
complementary monomial and the erased basis index of the very same multidegree. -/
theorem koszul_monomial_slot {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n q : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ) (hα : ∀ i, 0 < α i)
    (r : R) (s : {s : Face n // degree s = q+1}) (j : Fin (q+1)) :
    let S := faceEquivPowersetCard n (q+1) s
    let e := Set.powersetCard.ofFinEmbEquiv.symm S
    let t := (faceEquivPowersetCard n q).symm (eraseSlot S j)
    (MvPolynomial.X (e j) * MvPolynomial.monomial (exponent α (bit s.val)) r) ⊗ₜ[R]
      exteriorPower.ιMulti R q (j.removeNth (fun k => b (e k))) =
      MvPolynomial.monomial (exponent α (bit t.val)) r ⊗ₜ[R] b.exteriorPower q (eraseSlot S j) := by
  intro S e t
  have hm : e j ∈ S := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp ⟨j,rfl⟩
  change e j ∈ support s.val at hm
  have hb := (Finset.mem_filter.mp hm).2
  rw [X_mul_face_monomial R α s.val (e j) hb (hα _) r, wedge_removeNth_basis b S j,
    show bit t.val = Function.update (bit s.val) (e j) false from bits_eraseSlot s j]
end BGG.PolynomialKoszulFiber
