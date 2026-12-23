import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Algebra.Order.Field.Basic

/-! The sign descriptions of facets and their closures in §7.3.
Coordinates are shifted, so each wall is the kernel of one linear form. -/
set_option Elab.async false
noncomputable section
namespace BGG.Weight.FacetSigns
open scoped Classical
variable {ι k E : Type*} [Field k] [LinearOrder k]
  [AddCommGroup E] [Module k E] (A : ι → E →ₗ[k] k)
set_option maxHeartbeats 1500000


def positive (x : E) := {i | 0 < A i x}
def negative (x : E) := {i | A i x < 0}
def zeroWalls (x : E) := {i | A i x = 0}
def facet (x : E) := {y | positive A y = positive A x ∧ negative A y = negative A x}
def weak (x : E) := {y | positive A y ⊆ positive A x ∧ negative A y ⊆ negative A x}
def upper (x : E) := {y | positive A y = positive A x ∧ negative A y ⊆ negative A x}
def lower (x : E) := {y | positive A y ⊆ positive A x ∧ negative A y = negative A x}
def regular (x : E) := ∀ i, A i x ≠ 0

theorem sign_partition (x : E) (i : ι) :
    (i ∈ positive A x ∧ i ∉ negative A x ∧ i ∉ zeroWalls A x) ∨
    (i ∈ negative A x ∧ i ∉ positive A x ∧ i ∉ zeroWalls A x) ∨
    (i ∈ zeroWalls A x ∧ i ∉ positive A x ∧ i ∉ negative A x) := by
  simp only [positive,negative,zeroWalls,Set.mem_ofPred_eq]
  rcases lt_trichotomy (A i x) 0 with h|h|h
  · exact Or.inr (Or.inl ⟨h,not_lt.mpr h.le,h.ne⟩)
  · exact Or.inr (Or.inr ⟨h,not_lt.mpr h.le,not_lt.mpr h.ge⟩)
  · exact Or.inl ⟨h,not_lt.mpr h.le,h.ne'⟩

theorem mem_facet (x : E) : x ∈ facet A x := ⟨rfl,rfl⟩

theorem facet_eq {x y : E} (h : y ∈ facet A x) : facet A y = facet A x := by
  unfold facet
  rw [h.1,h.2]

theorem mem_weak_iff (x y : E) :
    y ∈ weak A x ↔ ∀ i, (0 < A i x → 0 ≤ A i y) ∧ (A i x < 0 → A i y ≤ 0) ∧
      (A i x = 0 → A i y = 0) := by
  simp only [weak,positive,negative,Set.mem_ofPred_eq,Set.subset_def]
  constructor
  · rintro ⟨hp,hn⟩ i
    specialize hp i
    specialize hn i
    exact ⟨fun h => le_of_not_gt (fun e => h.not_ge (hn e).le),
      fun h => le_of_not_gt (fun e => h.not_ge (hp e).le),fun h =>
        le_antisymm (le_of_not_gt (fun e => (hp e).ne' h)) (le_of_not_gt (fun e => (hn e).ne h))⟩
  · intro h
    constructor
    · intro i hi
      rcases lt_trichotomy (A i x) 0 with hl|hz|hp
      · exact (hi.not_ge ((h i).2.1 hl)).elim
      · exact (hi.ne' ((h i).2.2 hz)).elim
      · exact hp
    · intro i hi
      rcases lt_trichotomy (A i x) 0 with hl|hz|hp
      · exact hl
      · exact (hi.ne ((h i).2.2 hz)).elim
      · exact (hi.not_ge ((h i).1 hp)).elim

theorem facet_subset_upper (x : E) : facet A x ⊆ upper A x :=
  fun _ h => ⟨h.1,h.2.le⟩

theorem upper_subset_weak (x : E) : upper A x ⊆ weak A x := fun _ h => ⟨h.1.le,h.2⟩

theorem upper_trans {x y : E} (h : y ∈ upper A x) : upper A y ⊆ upper A x :=
  fun _ hz => ⟨hz.1.trans h.1,hz.2.trans h.2⟩

theorem weak_union (x : E) :
    weak A x = ⋃ y ∈ weak A x, facet A y := by
  ext z
  rw [Set.mem_iUnion₂]
  exact ⟨fun h => ⟨z,h,mem_facet A z⟩,fun ⟨_,hy,hz⟩ =>
    ⟨hz.1.le.trans hy.1,hz.2.le.trans hy.2⟩⟩

theorem nonpositive_on_facet (x : E) (i : ι) :
    (∀ t ∈ facet A x, A i t ≤ 0) ↔ A i x ≤ 0 := by
  constructor
  · exact fun h => h x (mem_facet A x)
  · intro h t ht
    exact le_of_not_gt fun hp => h.not_gt (show i ∈ positive A x from ht.1.le hp)

theorem upper_union (x : E) :
    upper A x = ⋃ y ∈ {z ∈ weak A x | ∀ i,
        (∀ t ∈ facet A z, A i t ≤ 0) ↔ ∀ t ∈ facet A x, A i t ≤ 0}, facet A y := by
  ext z
  simp only [Set.mem_iUnion,Set.mem_ofPred_eq,nonpositive_on_facet,exists_prop]
  constructor
  · intro h
    refine ⟨z,⟨upper_subset_weak A x h,?_⟩,mem_facet A z⟩
    intro i
    have he : 0 < A i z ↔ 0 < A i x := Set.ext_iff.mp h.1 i
    exact not_lt.symm.trans ((not_congr he).trans not_lt)
  · rintro ⟨y,⟨hy,h⟩,hz⟩
    refine ⟨hz.1.trans ?_,hz.2.le.trans hy.2⟩
    ext i
    exact not_le.symm.trans ((not_congr (h i)).trans not_le)

end BGG.Weight.FacetSigns
