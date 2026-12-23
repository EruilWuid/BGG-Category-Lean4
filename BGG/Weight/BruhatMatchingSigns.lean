import BGG.Weight.BruhatMatchingBoundary

/-! Existence of an incidence differential for a finite ranked graph
admitting a descending matching at each positive-rank vertex. -/
set_option Elab.async false
noncomputable section
namespace BGG.BruhatMatching
open scoped Classical
variable {V K : Type*} [Field K] {h : V → ℕ} {E : V → V → Prop}
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable [Fintype V] (height : ∀ {x y}, E x y → h y = h x + 1)
  (chooseDown : ∀ y, 0 < h y → ∃ m : Matching h E, down m y)

include height chooseDown in
theorem exists_truncated (K : Type*) [Field K] (n : ℕ) :
    ∃ s : V → V → K, Incidence h E n s ∧ SquareZero s := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => 0,fun x y => ⟨?_,fun _ => rfl⟩,fun _ _ => by simp⟩
    exact fun hxy => by have := height hxy.1;omega
  | succ n ih =>
    obtain ⟨s,hs,hz⟩ := ih
    have hx (y : V) (hy : h y = n+1) : ∃ v : V → K,
        (∀ x, Signed (E x y) (v x)) ∧ ∀ x, ∑ z, s x z * v z = 0 := by
      obtain ⟨m,hm⟩ := chooseDown y (by omega)
      exact ⟨column m s y,column_signed m hs hm hy,residue_zero m hs hm hy hz⟩
    let a := fun x y => if hy : h y = n+1 then (hx y hy).choose x else s x y
    have ha : Incidence h E (n+1) a := by
      intro x y
      by_cases hy : h y = n+1
      · simpa only [a,dite_eq_left hy,hy,le_refl,and_true] using (hx y hy).choose_spec.1 x
      · have he : h y ≤ n+1 ↔ h y ≤ n := by omega
        simp only [a,dite_eq_right hy,he]
        exact hs x y
    refine ⟨a,ha,fun x y => ?_⟩
    have he : ∑ z, a x z * a z y = ∑ z, s x z * a z y := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hzy : a z y = 0
      · rw [hzy,mul_zero,mul_zero]
      obtain ⟨hz',hy⟩ := (signed_ne_zero (ha z y)).mp hzy
      have hh : h z ≠ n+1 := by have := height hz';omega
      rw [show a x z = s x z from dite_eq_right hh]
    rw [he]
    by_cases hy : h y = n+1
    · simp only [a,dite_eq_left hy]
      exact (hx y hy).choose_spec.2 x
    · simp only [a,dite_eq_right hy]
      exact hz x y

include height chooseDown in
theorem exists_signs (K : Type*) [Field K] :
    ∃ s : V → V → K, (∀ x y, Signed (E x y) (s x y)) ∧ SquareZero s := by
  obtain ⟨s,hs,hz⟩ := exists_truncated (h:=h) (E:=E) height chooseDown K (Finset.univ.sup h)
  refine ⟨s,fun x y => ?_,hz⟩
  have hl : h y ≤ Finset.univ.sup h := Finset.le_sup (f:=h) (Finset.mem_univ y)
  simpa only [hl,and_true] using hs x y

end BGG.BruhatMatching
