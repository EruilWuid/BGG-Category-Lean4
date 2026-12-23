import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! A neighborhood can meet only the integer walls passing through its center. -/
noncomputable section
namespace BGG.Weight.AffineHyperplane
open Set

/-- Two nearest surrounding integer bounds exclude every other integer wall. -/
theorem integer_gap_interval (t : ℝ) :
    ∃ lo hi : ℝ, lo < t ∧ t < hi ∧
      ∀ z : ℤ, (z : ℝ) ≠ t → (z : ℝ) ≤ lo ∨ hi ≤ (z : ℝ) := by
  classical
  by_cases ht : ∃ m : ℤ, t = (m : ℝ)
  · obtain ⟨m,rfl⟩ := ht
    refine ⟨(m : ℝ)-1,(m : ℝ)+1,by linarith,by linarith,?_⟩
    intro z hz
    have hzm : z ≠ m := by intro h; subst z; exact hz rfl
    rcases lt_or_gt_of_ne hzm with h | h
    · left
      have hle : z ≤ m-1 := by omega
      exact_mod_cast hle
    · right
      have hle : m+1 ≤ z := by omega
      exact_mod_cast hle
  · have hlo : (⌊t⌋ : ℝ) < t := by
      rcases lt_or_eq_of_le (Int.floor_le t) with h | h
      · exact h
      · exact False.elim (ht ⟨⌊t⌋,h.symm⟩)
    refine ⟨(⌊t⌋ : ℝ),(⌊t⌋ : ℝ)+1,hlo,Int.lt_floor_add_one t,?_⟩
    intro z _
    by_cases hz : z ≤ ⌊t⌋
    · left; exact_mod_cast hz
    · right
      have hz' : ⌊t⌋+1 ≤ z := by omega
      exact_mod_cast hz'

/-- For finitely many continuous real-valued functions, all noncentral integer walls
keep their strict side throughout one common open neighborhood. -/
theorem exists_integerWall_neighborhood {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) (ξ : X) :
    ∃ U : Set X, IsOpen U ∧ ξ ∈ U ∧
      ∀ x ∈ U, ∀ i : ι, ∀ z : ℤ, (z : ℝ) ≠ f i ξ →
        (((z : ℝ) < f i x ↔ (z : ℝ) < f i ξ) ∧
          (f i x < (z : ℝ) ↔ f i ξ < (z : ℝ))) := by
  classical
  choose lo hi hlo hhi hgap using fun i : ι => integer_gap_interval (f i ξ)
  let U : Set X := ⋂ i, (f i) ⁻¹' Ioo (lo i) (hi i)
  have hopen : IsOpen U := isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (hf i))
  have hξ : ξ ∈ U := by
    exact mem_iInter.mpr (fun i => ⟨hlo i,hhi i⟩)
  refine ⟨U,hopen,hξ,?_⟩
  intro x hx i z hz
  have hx' : lo i < f i x ∧ f i x < hi i := mem_iInter.mp hx i
  rcases hgap i z hz with h | h
  · have ha : (z : ℝ) < f i x := lt_of_le_of_lt h hx'.1
    have hb : (z : ℝ) < f i ξ := lt_of_le_of_lt h (hlo i)
    exact ⟨by simp [ha,hb],by simp [not_lt_of_ge ha.le,not_lt_of_ge hb.le]⟩
  · have ha : f i x < (z : ℝ) := lt_of_lt_of_le hx'.2 h
    have hb : f i ξ < (z : ℝ) := lt_of_lt_of_le (hhi i) h
    exact ⟨by simp [not_lt_of_ge ha.le,not_lt_of_ge hb.le],by simp [ha,hb]⟩

end BGG.Weight.AffineHyperplane
