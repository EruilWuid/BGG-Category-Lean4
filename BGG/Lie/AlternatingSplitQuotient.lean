import Mathlib.LinearAlgebra.Alternating.Basic

namespace BGG.AlternatingSplitQuotient
variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

theorem descend_apply {n : ℕ} (q : M →ₗ[R] N) (s : N →ₗ[R] M) (hs : q.comp s = LinearMap.id)
    (a : M [⋀^Fin n]→ₗ[R] P) (ha : ∀ (v : Fin n → M) (i : Fin n), v i ∈ q.ker → a v = 0)
    (v : Fin n → M) : a.compLinearMap s (q ∘ v) = a v := by
  classical
  let w (t : Finset (Fin n)) (i : Fin n) := if i ∈ t then s (q (v i)) else v i
  have h (t : Finset (Fin n)) : a (w t) = a v := by
    induction t using Finset.induction_on with
    | empty => simpa [w]
    | @insert i t hi ih =>
      have he : w (insert i t) = Function.update (w t) i (s (q (v i))) := by
        funext j
        by_cases hj : j = i <;> simp [w, hj]
      have hz : a (Function.update (w t) i (s (q (v i)) - w t i)) = 0 := by
        apply ha _ i
        change q (Function.update (w t) i (s (q (v i)) - w t i) i) = 0
        simp only [Function.update_self, map_sub]
        rw [show q (s (q (v i))) = q (v i) from DFunLike.congr_fun hs (q (v i))]
        simp [w, hi]
      rw [a.map_update_sub, Function.update_eq_self] at hz
      rw [he]; exact (sub_eq_zero.mp hz).trans ih
  simpa [w, AlternatingMap.compLinearMap_apply, Function.comp_def] using h Finset.univ

theorem kernel_slot_of_first {n : ℕ} (q : M →ₗ[R] N) (a : M [⋀^Fin (n+1)]→ₗ[R] P)
    (h : ∀ v : Fin (n+1) → M, v 0 ∈ q.ker → a v = 0)
    (v : Fin (n+1) → M) (i : Fin (n+1)) (hi : v i ∈ q.ker) : a v = 0 := by
  by_cases he : (0 : Fin (n+1)) = i
  · subst i; exact h v hi
  · have hz := h (v ∘ Equiv.swap 0 i) (by simpa using hi)
    rw [a.map_swap v he] at hz
    exact neg_eq_zero.mp hz

end BGG.AlternatingSplitQuotient
