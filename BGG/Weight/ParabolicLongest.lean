import BGG.Weight.ParabolicDescent

/-! The longest parabolic element and the criterion by all right
descents. The order is the closure of increasing reflection steps. -/
set_option Elab.async false
noncomputable section
namespace BGG.RootWords.Parabolic
open Module
open scoped Classical
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced]
  [Fintype ι] (B : P.Base)
local notation "W" => RootPairing.weylGroup P
local notation "σ" => RootPairing.weylGroupToPerm P
local notation "s" => simple P B
local notation "t" => RootPairing.weylGroup.ofIdx P
local notation "ℓ" => length P B
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable (I : Finset B.support)
local notation "WI" => subgroup P B I
local notation "sI" => generator P B I
local notation "ht" => rank P B I

local notation "edge" => Cover P B I
local notation "step" => Step P B I
local notation "below" => Below P B I


def larger (i : I) (x : WI) := if edge x (x*sI i) then x*sI i else x

theorem larger_at_down {i : I} {x : WI} (hd : edge (x*sI i) x) :
    larger P B I i x = x := by
  rw [larger,ite_eq_right]
  intro h
  have := h.2
  have := hd.2
  omega

theorem larger_at_up {i : I} {x : WI} (hu : edge x (x*sI i)) :
    larger P B I i x = x*sI i := ite_eq_left hu

theorem below_larger (i : I) (x : WI) :
    below x (larger P B I i x) ∧ below (x*sI i) (larger P B I i x) := by
  rcases pair_cases P B I x i with h|h
  · rw [larger_at_up P B I h];exact ⟨.single h.1,.refl⟩
  · rw [larger_at_down P B I h];exact ⟨.refl,.single h.1⟩

theorem larger_step {x y : WI} (i : I) (e : step x y) :
    below (larger P B I i x) (larger P B I i y) := by
  rcases pair_cases P B I x i with h|h
  · rw [larger_at_up P B I h]
    rcases step_transport P B I i e with h'|h'
    · exact (Relation.ReflTransGen.single h').trans (below_larger P B I i y).2
    · rw [← h'];exact (below_larger P B I i _).1
  · rw [larger_at_down P B I h]
    exact (Relation.ReflTransGen.single e).trans (below_larger P B I i y).1

theorem larger_mono {x y : WI} (i : I) (e : below x y) :
    below (larger P B I i x) (larger P B I i y) := by
  induction e with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (larger_step P B I i e)

theorem top_of_descents (y : WI) (hy : ∀ i : I, edge (y*sI i) y) (x : WI) :
    below x y := by
  suffices ∀ n : ℕ, ∀ z : WI, ht z = n → below z y from this _ x rfl
  intro n
  induction n with
  | zero =>
    intro z hz
    rw [rank_zero P B I z hz]
    exact one_below P B I y
  | succ n ih =>
    intro z hz
    obtain ⟨i,hi⟩ := descent P B I z (by omega)
    have hlen := hi.2
    have hle := larger_mono P B I i (ih (z*sI i) (by omega))
    rw [larger_at_down P B I (hy i)] at hle
    have hup : edge (z*sI i) (z*sI i*sI i) := by rw [pair_twice];exact hi
    rw [larger_at_up P B I hup,pair_twice] at hle
    exact hle

def longestLabel : WI :=
  (Finset.exists_max_image (Finset.univ : Finset (WI)) (ht) Finset.univ_nonempty).choose

local notation "wI" => longestLabel P B I

theorem bound (x : WI) : ht x ≤ ht (wI) :=
  (Finset.exists_max_image (Finset.univ : Finset (WI)) (ht) Finset.univ_nonempty).choose_spec.2
    x (Finset.mem_univ x)

theorem longest_descends (i : I) : edge ((wI)*sI i) (wI) := by
  apply (pair_cases P B I (wI) i).resolve_left
  intro h
  exact (not_lt_of_ge (bound P B I _)) (step_strict P B I h.1)

theorem below_longest (x : WI) : below x (wI) :=
  top_of_descents P B I (wI) (longest_descends P B I) x

theorem unique_top {x : WI} (hx : ht (wI) ≤ ht x) : x = wI :=
  (below_rank P B I (below_longest P B I x)).resolve_right (not_lt_of_ge hx)

theorem ascent {x : WI} (hx : x ≠ wI) : ∃ i : I, edge x (x*sI i) := by
  by_contra! hn
  have hd (i : I) := (pair_cases P B I x i).resolve_left (hn i)
  obtain he|he := below_rank P B I (top_of_descents P B I x hd (wI))
  · exact hx he.symm
  · exact (not_lt_of_ge (bound P B I x)) he

end BGG.RootWords.Parabolic
