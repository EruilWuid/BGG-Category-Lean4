import BGG.Lie.PolynomialKoszulFaceArray

/-! Signed insertion at any chosen active polynomial coordinate. -/
noncomputable section
namespace BGG.PolynomialKoszulFiber
variable (R : Type*) [CommRing R]

/-- Insert index i, with the sign determined by the preceding occupied positions. -/
def insertIndex {n : ℕ} (i : Fin n) : (Face n → R) →ₗ[R] (Face n → R) where
  toFun a s := if bit s i then (-1 : R)^before s i * a (dropBit s i) else 0
  map_add' a b := by funext s; cases h : bit s i <;> simp [h,mul_add]
  map_smul' c a := by funext s; cases h : bit s i <;> simp [h,smul_eq_mul,mul_left_comm]

theorem insertIndex_zero (n : ℕ) :
    insertIndex R (0 : Fin (n+1)) = insertHead R n := by
  apply LinearMap.ext; intro a; funext s
  obtain ⟨b,t⟩ := s
  cases b <;> simp [insertIndex,insertHead,bit,before,dropBit]

theorem insertIndex_succ_false {n : ℕ} (j : Fin n) (a : Face (n+1) → R) (t : Face n) :
    insertIndex R j.succ a (false,t) = insertIndex R j (fun s => a (false,s)) t := by
  simp [insertIndex,bit,before,dropBit]

theorem insertIndex_succ_true {n : ℕ} (j : Fin n) (a : Face (n+1) → R) (t : Face n) :
    insertIndex R j.succ a (true,t) = -insertIndex R j (fun s => a (true,s)) t := by
  cases h : bit t j <;> simp [insertIndex,bit,before,dropBit,h,pow_succ]

/-- The insertion at any coordinate contracts the signed deletion boundary. -/
theorem contraction_at {n : ℕ} (i : Fin n) (a : Face n → R) :
    boundary R n (insertIndex R i a) + insertIndex R i (boundary R n a) = a := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (motive := fun k => boundary R (n+1) (insertIndex R k a) + insertIndex R k (boundary R (n+1) a) = a) ?_ (fun j => ?_) i
    · rw [insertIndex_zero]; exact contraction R n a
    · let b : Face n → R := fun t => a (false,t)
      let c : Face n → R := fun t => a (true,t)
      let d := boundary R n
      let h := insertIndex R j
      have h0 : (fun t => insertIndex R j.succ a (false,t)) = h b :=
        funext (insertIndex_succ_false R j a)
      have h1 : (fun t => insertIndex R j.succ a (true,t)) = -(h c) :=
        funext (insertIndex_succ_true R j a)
      funext s
      obtain ⟨v,t⟩ := s
      cases v
      · change d _ t + insertIndex R j.succ a (true,t) +
          insertIndex R j.succ (boundary R (n+1) a) (false,t) = b t
        rw [h0,insertIndex_succ_true,insertIndex_succ_false]
        change d (h b) t + -(h c t) + h (d b + c) t = b t
        rw [map_add,Pi.add_apply]
        have hi := congrFun (ih j b) t
        change d (h b) t + h (d b) t = b t at hi
        rw [← hi]; abel
      · change -(d _ t) + insertIndex R j.succ (boundary R (n+1) a) (true,t) = c t
        rw [h1,insertIndex_succ_true]
        change -(d (-(h c)) t) + -(h (-(d c)) t) = c t
        simpa only [map_neg,Pi.neg_apply,neg_neg] using
          (show d (h c) t + h (d c) t = c t from congrFun (ih j c) t)

/-- A homogeneous coefficient array gains one exterior degree under insertion. -/
theorem insertIndex_degree {n q : ℕ} (i : Fin n) (a : Face n → R)
    (ha : ∀ s, degree s ≠ q → a s = 0) (s : Face n) (hs : degree s ≠ q+1) :
    insertIndex R i a s = 0 := by
  cases hb : bit s i
  · simp [insertIndex,hb]
  · have hd := PolynomialKoszul.degree_dropBit s i hb
    have hz := ha (dropBit s i) (by omega)
    simp [insertIndex,hb,hz]

/-- A multidegree allows precisely faces supported at its positive exponents. -/
def Admissible {n : ℕ} (α : Fin n → ℕ) (s : Face n) : Prop :=
  ∀ j, bit s j = true → 0 < α j

/-- Choosing a positive coordinate prevents the primitive from introducing an inactive variable. -/
theorem insertIndex_admissible {n : ℕ} (α : Fin n → ℕ) (i : Fin n) (hi : 0 < α i)
    (a : Face n → R) (ha : ∀ s, ¬ Admissible α s → a s = 0) (s : Face n)
    (hs : ¬ Admissible α s) : insertIndex R i a s = 0 := by
  have ht : ¬ Admissible α (dropBit s i) := by
    intro h
    apply hs
    intro j hj
    by_cases he : j = i
    · simpa only [he] using hi
    · apply h j
      rw [bit_dropBit,Function.update_of_ne he]
      exact hj
  simp [insertIndex, ha _ ht]

/-- A homogeneous admissible cycle in any nonzero multidegree has an admissible homogeneous primitive. -/
theorem exact_admissible {n q : ℕ} (α : Fin n → ℕ) (i : Fin n) (hi : 0 < α i)
    (a : Face n → R) (hdegree : ∀ s, degree s ≠ q → a s = 0)
    (hadm : ∀ s, ¬ Admissible α s → a s = 0) (hz : boundary R n a = 0) :
    ∃ c : Face n → R, (∀ s, degree s ≠ q+1 → c s = 0) ∧
      (∀ s, ¬ Admissible α s → c s = 0) ∧ boundary R n c = a := by
  refine ⟨insertIndex R i a, insertIndex_degree R i a hdegree,
    insertIndex_admissible R α i hi a hadm, ?_⟩
  simpa only [hz,map_zero,add_zero] using contraction_at R i a
end BGG.PolynomialKoszulFiber
