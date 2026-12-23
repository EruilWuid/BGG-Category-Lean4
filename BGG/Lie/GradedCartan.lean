import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel

/-! A graded Cartan relation gives square-zero by induction on insertion generators. -/
noncomputable section
namespace BGG.GradedCartan

variable {R L : Type*} [Ring R] [LieRing L]
variable {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
variable (D : ∀ n, C (n+1) →ₗ[R] C n)
  (E : ∀ n, L → C n →ₗ[R] C (n+1))
  (Q : ∀ n, L → C n →ₗ[R] C n)

/-- To compare linear maps on the next degree it suffices to compare insertions. -/
theorem agree_of_insertions
    (hSpan : ∀ n, Submodule.span R {v | ∃ x w, E n x w = v} = ⊤)
    {V : Type*} [AddCommGroup V] [Module R V] (n : ℕ)
    (f g : C (n+1) →ₗ[R] V) (h : ∀ x w, f (E n x w) = g (E n x w)) : f = g := by
  have hz : (⊤ : Submodule R (C (n+1))) ≤ (f - g).ker := by
    rw [← hSpan n]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, w, rfl⟩
    exact sub_eq_zero.mpr (h x w)
  ext v
  exact sub_eq_zero.mp (hz (Submodule.mem_top : v ∈ (⊤ : Submodule R (C (n+1)))))

variable (hSpan : ∀ n, Submodule.span R {v | ∃ x w, E n x w = v} = ⊤)
  (hAnti : ∀ n x y v, Q n y (Q n x v) - Q n x (Q n y v) = Q n ⁅x,y⁆ v)
  (hQI : ∀ n x y v, Q (n+1) x (E n y v) = E n y (Q n x v) - E n ⁅x,y⁆ v)
  (hZero : ∀ x v, D 0 (E 0 x v) = Q 0 x v)
  (hCartan : ∀ n x v, D (n+1) (E (n+1) x v) = Q (n+1) x v - E n x (D n v))

include hSpan hAnti hQI hZero hCartan

/-- The commutation of the boundary and the degree-zero action follows from the insertion
relation and the anti Lie bracket relation, by induction on degree. -/
theorem boundary_action_commutes (n : ℕ) (x : L) (v : C (n+1)) :
    D n (Q (n+1) x v) = Q n x (D n v) := by
  induction n with
  | zero =>
    have he := agree_of_insertions E hSpan 0 ((D 0).comp (Q 1 x)) ((Q 0 x).comp (D 0))
      (fun y w => by
        change D 0 (Q 1 x (E 0 y w)) = Q 0 x (D 0 (E 0 y w))
        simp only [hQI, map_sub, hZero]
        apply sub_eq_iff_eq_add.mpr
        simpa only [add_comm] using sub_eq_iff_eq_add.mp (hAnti 0 x y w))
    exact DFunLike.congr_fun he v
  | succ n ih =>
    have he := agree_of_insertions E hSpan (n+1) ((D (n+1)).comp (Q (n+2) x))
      ((Q (n+1) x).comp (D (n+1))) (fun y w => by
        change D (n+1) (Q (n+2) x (E (n+1) y w)) =
          Q (n+1) x (D (n+1) (E (n+1) y w))
        simp only [hQI, map_sub, hCartan, ih]
        rw [sub_eq_iff_eq_add.mp (hAnti (n+1) x y w)]
        abel)
    exact DFunLike.congr_fun he v

/-- Under the graded Cartan relations the actual linear boundary squares to zero. -/
theorem boundary_squared (n : ℕ) : (D n).comp (D (n+1)) = 0 := by
  have hc := boundary_action_commutes D E Q hSpan hAnti hQI hZero hCartan
  induction n with
  | zero =>
    apply agree_of_insertions E hSpan 1
    intro x w
    change D 0 (D 1 (E 1 x w)) = 0
    rw [hCartan, map_sub, hc, hZero, sub_self]
  | succ n ih =>
    apply agree_of_insertions E hSpan (n+2)
    intro x w
    change D (n+1) (D (n+2) (E (n+2) x w)) = 0
    rw [hCartan, map_sub, hc, hCartan]
    have hz : D n (D (n+1) w) = 0 := DFunLike.congr_fun ih w
    rw [hz, map_zero, sub_zero, sub_self]

end BGG.GradedCartan
