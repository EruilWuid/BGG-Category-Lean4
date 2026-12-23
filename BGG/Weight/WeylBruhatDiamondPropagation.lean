import BGG.Weight.WeylBruhatThinness

noncomputable section
namespace BGG.Weight
open Module LieAlgebra.IsKilling
open scoped BigOperators
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

theorem propagate_diamond {u v : (rootSystem H).weylGroup} (h : WeylBruhatLE H Δ u v)
    (hg : weylLength H Δ v = weylLength H Δ u + 2)
    [Fintype (Mid H Δ u v)] (a : (rootSystem H).weylGroup → (rootSystem H).weylGroup → K)
    (hd : ∑ z : Mid H Δ u v, a u z * a z v = 0)
    (x y : Mid H Δ u v) (hne : x ≠ y) (hux : a u x ≠ 0) (hxv : a x v ≠ 0) :
    a u y ≠ 0 ∧ a y v ≠ 0 := by
  classical
  have hc := rank_two_thin H Δ h hg
  rw [Nat.card_eq_fintype_card] at hc
  have ht : ({x,y} : Finset (Mid H Δ u v)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hne, hc]
  rw [← ht, Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at hd
  have hy : a u y * a y v ≠ 0 := by
    intro hz
    rw [hz, add_zero] at hd
    exact mul_ne_zero hux hxv hd
  exact ⟨left_ne_zero_of_mul hy, right_ne_zero_of_mul hy⟩

end BGG.Weight
