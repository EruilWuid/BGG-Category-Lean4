import BGG.Center.RootWallMatrixOrder
import Mathlib.LinearAlgebra.Matrix.Block

/-! Replacing selected basis columns by vectors with the same top filtered
coordinates. This is the change of basis used in §5.9, step (2). -/
set_option Elab.async false
noncomputable section
namespace BGG.Center
open Matrix
open scoped Classical
variable {R J I : Type*} [CommRing R] [Fintype J] [DecidableEq J]
set_option backward.isDefEq.respectTransparency false

theorem det_eq_one_of_identity_blocks (A : Matrix J J R) (d : J → ℕ)
    (hA : ∀ i j, d j ≤ d i → A i j = if i=j then 1 else 0) : A.det = 1 := by
  have ht : A.BlockTriangular d := by
    intro i j h
    rw [hA _ _ h.le,ite_eq_right (show i ≠ j from fun he => by subst j; omega)]
  rw [ht.det]
  apply Finset.prod_eq_one
  intro k _
  have he : A.toSquareBlock d k = 1 := by
    ext i j
    change A i.val j.val = _
    rw [hA _ _ (le_of_eq (j.property.trans i.property.symm)), Matrix.one_apply]
    simp only [Subtype.ext_iff]
  rw [he,Matrix.det_one]

def replaceColumns (s : I → J) (c : I → J → R) : Matrix J J R :=
  Matrix.of fun i => Function.extend s (fun t => c t i) (fun j => if i=j then 1 else 0)

omit [Fintype J] in
theorem replaceColumns_at (s : I → J) (hs : Function.Injective s) (c : I → J → R)
    (t : I) (i : J) : replaceColumns s c i (s t) = c t i :=
  hs.extend_apply (fun t => c t i) (fun j => if i=j then 1 else 0) t

omit [Fintype J] in
theorem replaceColumns_outside (s : I → J) (c : I → J → R) (j : J) (hj : j ∉ Set.range s)
    (i : J) : replaceColumns s c i j = if i=j then 1 else 0 :=
  Function.extend_apply' (fun t => c t i) (fun k => if i=k then 1 else 0) j hj

theorem det_replaceColumns (s : I → J) (hs : Function.Injective s) (c : I → J → R)
    (d : J → ℕ) (hc : ∀ t i, d (s t) ≤ d i → c t i = if i=s t then 1 else 0) :
    (replaceColumns s c).det = 1 := by
  apply det_eq_one_of_identity_blocks _ d
  intro i j h
  by_cases hj : j ∈ Set.range s
  · obtain ⟨t,rfl⟩ := hj
    rw [replaceColumns_at s hs, hc t i h]
  · exact replaceColumns_outside s c j hj i

theorem congruence_by_filtered_columns [Fintype I] (M : Matrix J J R) (q : R)
    (s : I → J) (hs : Function.Injective s) (c : I → J → R)
    (d : J → ℕ) (hc : ∀ t i, d (s t) ≤ d i → c t i = if i=s t then 1 else 0)
    (hq : ∀ t i, q ∣ (M.mulVec (c t)) i) :
    let A := replaceColumns s c
    A.det = 1 ∧ (A.transpose * M * A).det = M.det ∧
      (∀ t i, q ∣ (A.transpose * M * A) i (s t)) ∧ q ^ Fintype.card I ∣ M.det := by
  let A := replaceColumns s c
  have ha : A.det = 1 := det_replaceColumns s hs c d hc
  have hd : (A.transpose * M * A).det = M.det := by
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,ha,one_mul,mul_one]
  have hcols (t : I) (i : J) : q ∣ (A.transpose * M * A) i (s t) := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    apply Finset.dvd_sum
    intro j _
    apply dvd_mul_of_dvd_right
    rw [Matrix.mul_apply]
    simp only [A,replaceColumns_at s hs]
    exact hq t j
  refine ⟨ha,hd,hcols,?_⟩
  have hcard : (Finset.univ.image s).card = Fintype.card I := by
    rw [Finset.card_image_of_injective _ hs,Finset.card_univ]
  rw [← hd,← hcard]
  apply pow_card_dvd_det_of_columns
  intro j hj
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hj
  exact hcols t

end BGG.Center
