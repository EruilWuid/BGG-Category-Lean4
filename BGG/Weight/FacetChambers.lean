import BGG.Weight.FacetSigns
import Mathlib.Data.Finset.Max

/-! Upper closures pick out a unique chamber. This holds over any ordered
field for a finite family of walls admitting a common positive direction. -/
set_option Elab.async false
noncomputable section
namespace BGG.Weight.FacetSigns
open scoped Classical
variable {ι k E : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [AddCommGroup E] [Module k E] (A : ι → E →ₗ[k] k)
set_option maxHeartbeats 1500000


omit [IsStrictOrderedRing k] in
theorem upper_regular_iff {c x : E} (hc : regular A c) :
    x ∈ upper A c ↔ positive A x = positive A c := by
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  intro i hi
  change A i x < 0 at hi
  change A i c < 0
  apply lt_of_le_of_ne _ (hc i)
  exact le_of_not_gt fun hp => hi.not_ge
    (show 0 < A i x from h.ge (show i ∈ positive A c from hp)).le

omit [IsStrictOrderedRing k] in
theorem chamber_eq {c d : E} (hc : regular A c) (hd : regular A d)
    (he : positive A c = positive A d) : facet A c = facet A d := by
  have hcd := (upper_regular_iff A hd).mpr he
  have hdc := (upper_regular_iff A hc).mpr he.symm
  exact facet_eq A (show c ∈ facet A d from ⟨he,Set.Subset.antisymm hcd.2 hdc.2⟩)

omit [IsStrictOrderedRing k] in
theorem upper_inclusion {x y : E} (h : facet A y ⊆ upper A x) : upper A y ⊆ upper A x :=
  upper_trans A (h (mem_facet A y))

omit [IsStrictOrderedRing k] in
theorem dominant_upper {x : E} (h : ∀ i, 0 < A i x) : upper A x = facet A x := by
  apply Set.Subset.antisymm _ (facet_subset_upper A x)
  intro y hy
  refine ⟨hy.1,Set.Subset.antisymm hy.2 ?_⟩
  intro i hi
  exact ((h i).not_ge (show A i x < 0 from hi).le).elim

variable [Fintype ι]

theorem downward_step (x z : E) (hz : ∀ i, 0 < A i z) :
    ∃ ε : k, 0 < ε ∧ ∀ i, (0 < A i x → 0 < A i (x-ε • z)) ∧
        (A i x ≤ 0 → A i (x-ε • z) < 0) := by
  let f (i : ι) := if 0 < A i x then A i x / A i z else 1
  have hf (i : ι) : 0 < f i := by
    unfold f
    split
    · exact div_pos (by assumption) (hz i)
    · exact one_pos
  let s := insert (1:k) (Finset.univ.image f)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  let a := s.min' hs
  have ha : 0 < a := by
    have hm : a ∈ insert (1:k) (Finset.univ.image f) := s.min'_mem hs
    rcases Finset.mem_insert.mp hm with he|he
    · rw [he]; exact one_pos
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
      exact hi ▸ hf i
  refine ⟨a/2,half_pos ha,?_⟩
  intro i
  rw [map_sub,map_smul,smul_eq_mul]
  constructor
  · intro hx
    have hle : a ≤ f i := s.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    rw [show f i = _ from ite_eq_left hx] at hle
    exact sub_pos.mpr ((lt_div_iff₀ (hz i)).mp ((half_lt_self ha).trans_le hle))
  · intro hx
    exact sub_neg.mpr (hx.trans_lt (mul_pos (half_pos ha) (hz i)))

theorem exists_upper_chamber (x z : E) (hz : ∀ i, 0 < A i z) :
    ∃ c, regular A c ∧ facet A x ⊆ upper A c := by
  obtain ⟨ε,_,he⟩ := downward_step A x z hz
  let c := x-ε • z
  have hc : regular A c := by
    intro i
    rcases lt_or_ge 0 (A i x) with hp|hn
    · exact ((he i).1 hp).ne'
    · exact ((he i).2 hn).ne
  have hp : positive A x = positive A c := by
    ext i
    exact ⟨(he i).1,fun h => lt_of_not_ge (fun hn => ((he i).2 hn).not_ge
      (show 0 < A i c from h).le)⟩
  exact ⟨c,hc,fun _ h => (upper_regular_iff A hc).mpr (h.1.trans hp)⟩

theorem unique_upper_chamber (x z : E) (hz : ∀ i, 0 < A i z) :
    ∃! C : Set E, ∃ c, regular A c ∧ C = facet A c ∧ facet A x ⊆ upper A c := by
  obtain ⟨c,hc,hs⟩ := exists_upper_chamber A x z hz
  refine ⟨facet A c,⟨c,hc,rfl,hs⟩,?_⟩
  rintro _ ⟨d,hd,rfl,ht⟩
  exact chamber_eq A hd hc ((ht (mem_facet A x)).1.symm.trans (hs (mem_facet A x)).1)

end BGG.Weight.FacetSigns
