import BGG.Enveloping.PBW.Relations
import Mathlib.Tactic.Abel

namespace BGG.PBW
open Module
variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] {n : ℕ}

/-- Linear insertion into an arbitrary word-valued function. -/
noncomputable def insertLetter (b : Basis (Fin n) R L) (f : List (Fin n) → M)
    (p q : List (Fin n)) : L →ₗ[R] M :=
  b.constr R (fun i => f (p ++ i :: q))

@[simp] theorem insertLetter_basis (b : Basis (Fin n) R L) (f : List (Fin n) → M)
    (p q : List (Fin n)) (i : Fin n) : insertLetter b f p q (b i) = f (p ++ i :: q) := by
  simp [insertLetter]

theorem insertLetter_eq_sum (b : Basis (Fin n) R L) (f : List (Fin n) → M)
    (p q : List (Fin n)) (x : L) :
    insertLetter b f p q x = ∑ i : Fin n, b.repr x i • f (p ++ i :: q) := by
  have h := congrArg (insertLetter b f p q) (b.sum_repr x)
  rw [map_sum] at h
  simpa only [map_smul, insertLetter_basis] using h.symm

/-- Extend a two-letter relation linearly in its first letter, still in the free target module. -/
theorem insertLetter_exchange (b : Basis (Fin n) R L) (f : List (Fin n) → M)
    (p q : List (Fin n)) (j : Fin n)
    (h : ∀ i, f (p ++ i :: j :: q) = f (p ++ j :: i :: q) +
      insertLetter b f p q ⁅b i, b j⁆) (x : L) :
    insertLetter b f p (j :: q) x = insertLetter b f (p ++ [j]) q x +
      insertLetter b f p q ⁅x, b j⁆ := by
  let br : L →ₗ[R] L :=
    { toFun := fun x => ⁅x, b j⁆
      map_add' := by intros; exact add_lie _ _ _
      map_smul' := by intros; exact smul_lie _ _ _ }
  have he : insertLetter b f p (j :: q) =
      insertLetter b f (p ++ [j]) q + (insertLetter b f p q).comp br := by
    apply b.ext
    intro i
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, insertLetter_basis,
      br, LinearMap.coe_mk, AddHom.coe_mk, List.append_assoc, List.singleton_append] using h i
  exact congrArg (fun g : L →ₗ[R] M => g x) he

/-- The Jacobi identity in the exact sign convention of the overlapping PBW reductions. -/
theorem overlap_jacobi (x y z : L) :
    ⁅⁅y, z⁆, x⁆ + ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ := by
  have h := leibniz_lie x y z
  rw [← lie_skew (x := x) (y := ⁅y, z⁆),
      ← lie_skew (x := y) (y := ⁅x, z⁆)] at h
  have h' := congrArg (fun t : L => t + ⁅⁅y, z⁆, x⁆ + ⁅⁅x, z⁆, y⁆) h
  calc
    _ = (⁅⁅x, y⁆, z⁆ + -⁅⁅x, z⁆, y⁆) + ⁅⁅y, z⁆, x⁆ + ⁅⁅x, z⁆, y⁆ := by abel
    _ = -⁅⁅y, z⁆, x⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅x, z⁆, y⁆ := h'.symm
    _ = _ := by abel

/-- The overlapping three-letter diamond, using only lower-word exchange relations.
The equality lives in the arbitrary module `M`, not in the enveloping algebra. -/
theorem overlap_diamond (b : Basis (Fin n) R L) (f : List (Fin n) → M)
    (p q : List (Fin n)) (x y z : Fin n)
    (hpair : ∀ i j, f (p ++ i :: j :: q) = f (p ++ j :: i :: q) +
      insertLetter b f p q ⁅b i, b j⁆)
    (h₁ : f (p ++ y :: x :: z :: q) = f (p ++ y :: z :: x :: q) +
      insertLetter b f (p ++ [y]) q ⁅b x, b z⁆)
    (h₂ : f (p ++ y :: z :: x :: q) = f (p ++ z :: y :: x :: q) +
      insertLetter b f p (x :: q) ⁅b y, b z⁆)
    (h₃ : f (p ++ x :: z :: y :: q) = f (p ++ z :: x :: y :: q) +
      insertLetter b f p (y :: q) ⁅b x, b z⁆)
    (h₄ : f (p ++ z :: x :: y :: q) = f (p ++ z :: y :: x :: q) +
      insertLetter b f (p ++ [z]) q ⁅b x, b y⁆) :
    f (p ++ y :: x :: z :: q) + insertLetter b f p (z :: q) ⁅b x, b y⁆ =
      f (p ++ x :: z :: y :: q) + insertLetter b f (p ++ [x]) q ⁅b y, b z⁆ := by
  have he₁ := insertLetter_exchange b f p q x (fun i => hpair i x) ⁅b y, b z⁆
  have he₂ := insertLetter_exchange b f p q y (fun i => hpair i y) ⁅b x, b z⁆
  have he₃ := insertLetter_exchange b f p q z (fun i => hpair i z) ⁅b x, b y⁆
  have hj := congrArg (insertLetter b f p q) (overlap_jacobi (b x) (b y) (b z))
  rw [map_add] at hj
  rw [h₁, h₂, h₃, h₄, he₁, he₂, he₃, ← hj]
  abel
end BGG.PBW

