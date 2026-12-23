import BGG.Weight.BruhatMatching

/-! A new incidence column is a cycle. The ascending rows cancel in
pairs. The descending rows are then forced by the old square-zero
identity, applied one degree lower. -/
set_option Elab.async false
noncomputable section
namespace BGG.BruhatMatching
open scoped Classical
variable {V K : Type*} [Field K] {h : V → ℕ} {E : V → V → Prop}
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable [Fintype V] (m : Matching h E)
local notation "t" => Matching.pair m
variable {s : V → V → K} {N : ℕ} (hs : Incidence h E N s)
  {y : V} (hy : down m y) (hn : h y = N+1)


def residue (s : V → V → K) (y x : V) := ∑ z, s x z * column m s y z

include hs hy hn in
theorem residue_up {x : V} (hx : up m x) : residue m s y x = 0 := by
  have hne : t y ≠ t x := fun he => up_not_down m hx (m.invol.injective he ▸ hy)
  have hsub : ({t y,t x} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  rw [residue,← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne,column_pair,mul_one,column_down m s hy (down_paired m hx),m.invol]
    by_cases he : s x (t y) = 0
    · simp [he]
    · have hv := ((signed_ne_zero (hs x (t y))).mp he).1
      have hk : h (t x) ≤ N := by
        have := m.height hx
        have := m.height hy
        have := m.height hv
        omega
      have hsq := signed_sq (hs x (t x)) ⟨hx,hk⟩
      rw [mul_neg,← mul_assoc,hsq,one_mul,add_neg_cancel]
  · intro z _ hz
    by_cases he : s x z = 0
    · rw [he,zero_mul]
    have h₁ := ((signed_ne_zero (hs x z)).mp he).1
    have h₂ : z ≠ t y := fun h' => hz (by simp [h'])
    have h₃ : ¬ down m z := fun hh => hz (by rw [m.mixed hx hh h₁];simp)
    rw [column,ite_eq_right h₂,ite_eq_right h₃,mul_zero]

theorem residue_cycle (hz : SquareZero s) (x : V) :
    ∑ u, s x u * residue m s y u = 0 := by
  simp only [residue,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun z _ => by rw [← Finset.sum_mul,hz,zero_mul]

include hs hy hn in
theorem residue_height {x : V} (hx : residue m s y x ≠ 0) : h x + 2 = h y := by
  obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have h₁ := ((signed_ne_zero (hs x z)).mp (left_ne_zero_of_mul hz)).1
  have h₂ := (signed_ne_zero (column_signed m hs hy hn z)).mp (right_ne_zero_of_mul hz)
  rw [m.height h₂,m.height h₁]

include hs hy hn in
theorem residue_zero (hz : SquareZero s) (x : V) : residue m s y x = 0 := by
  rcases up_or_down m x with hx|hx
  · exact residue_up m hs hy hn hx
  by_contra hr
  have hh := residue_height m hs hy hn hr
  have hx' := up_paired m hx
  have hc := residue_cycle m (y:=y) hz (t x)
  rw [Finset.sum_eq_single x] at hc
  · exact mul_ne_zero ((signed_ne_zero (hs _ _)).mpr ⟨hx,by omega⟩) hr hc
  · intro z _ hne
    by_cases he : s (t x) z = 0
    · rw [he,zero_mul]
    have hed := ((signed_ne_zero (hs _ _)).mp he).1
    have hu : up m z := (up_or_down m z).resolve_right fun hd =>
      hne ((m.mixed hx' hd hed).trans (m.invol x))
    rw [residue_up m hs hy hn hu,mul_zero]
  · simp

end BGG.BruhatMatching
