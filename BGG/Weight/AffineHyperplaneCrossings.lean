import BGG.Weight.AffineHyperplaneGeneric
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.IntermediateValue

/-! Actual finite integer-wall crossing events and constant sides between events. -/
noncomputable section
namespace BGG.Weight.AffineHyperplane
open Set

/-- The real value of an affine functional along a parameter line. -/
def lineValue (a b t : ℝ) : ℝ := (1-t)*a+t*b

/-- The unique candidate time for crossing a nonconstant integer wall. -/
def wallTime (a b : ℝ) (n : ℤ) : ℝ := ((n:ℝ)-a)/(b-a)

/-- Solving the affine wall equation. -/
theorem lineValue_eq_integer_iff (a b t : ℝ) (n : ℤ) (hab : b-a ≠ 0) :
    lineValue a b t = (n:ℝ) ↔ t=wallTime a b n := by
  rw [wallTime, eq_div_iff hab]
  unfold lineValue
  constructor <;> intro h <;> nlinarith [h]

/-- Values on a closed segment remain between their endpoint values. -/
theorem lineValue_mem_Icc (a b t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    lineValue a b t ∈ Icc (min a b) (max a b) := by
  unfold lineValue
  rcases le_total a b with h|h
  · simp only [min_eq_left h,max_eq_right h,mem_Icc]
    constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
  · simp only [min_eq_right h,max_eq_left h,mem_Icc]
    constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]

/-- An actual crossed integer lies in an explicit finite integer interval. -/
theorem crossed_integer_bounds (a b t : ℝ) (n : ℤ) (ht : t ∈ Icc (0:ℝ) 1)
    (he : lineValue a b t = (n:ℝ)) :
    n ∈ Finset.Icc ⌊min a b⌋ ⌈max a b⌉ := by
  have hn := lineValue_mem_Icc a b t ht
  rw [he] at hn
  rw [Finset.mem_Icc]
  constructor
  · exact_mod_cast (Int.floor_le (min a b)).trans hn.1
  · exact_mod_cast hn.2.trans (Int.le_ceil (max a b))

variable {ι : Type*} [Fintype ι]

/-- All distinct interior crossing events; different labels for the same wall are merged. -/
def crossingTimes (a b : ι → ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ.biUnion fun i =>
    (Finset.Icc ⌊min (a i) (b i)⌋ ⌈max (a i) (b i)⌉).image (wallTime (a i) (b i))).filter
      (fun t => 0<t ∧ t<1)

/-- The finite event set is exactly the set of actual interior integer-wall intersections. -/
theorem mem_crossingTimes (a b : ι → ℝ) (ha : ∀ (i : ι) (n : ℤ), a i ≠ (n:ℝ)) (t : ℝ) :
    t ∈ crossingTimes a b ↔ t ∈ Ioo (0:ℝ) 1 ∧
      ∃ i : ι, ∃ n : ℤ, lineValue (a i) (b i) t = (n:ℝ) := by
  classical
  simp only [crossingTimes, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_image]
  constructor
  · rintro ⟨⟨i,n,hn,hnt⟩,ht⟩
    refine ⟨ht,i,n,?_⟩
    have hab : b i-a i ≠ 0 := by
      intro hz
      have : t=0 := by rw [← hnt,wallTime,hz,div_zero]
      exact (ne_of_gt ht.1) this
    exact (lineValue_eq_integer_iff _ _ _ _ hab).mpr hnt.symm
  · rintro ⟨ht,i,n,he⟩
    have hab : b i-a i ≠ 0 := by
      intro hz
      have hba : b i=a i := sub_eq_zero.mp hz
      apply ha i n
      simp only [lineValue,hba] at he
      nlinarith [he]
    exact ⟨⟨i,n,crossed_integer_bounds _ _ _ n ⟨ht.1.le,ht.2.le⟩ he,
      ((lineValue_eq_integer_iff _ _ _ _ hab).mp he).symm⟩,ht⟩

/-- Include the endpoints so every open gap has explicit consecutive boundaries. -/
def crossingBoundaries (a b : ι → ℝ) : Finset ℝ := insert 0 (insert 1 (crossingTimes a b))

/-- The actual crossing boundaries in strictly increasing order. -/
def orderedBoundaries (a b : ι → ℝ) : Fin (crossingBoundaries a b).card ↪o ℝ :=
  (crossingBoundaries a b).orderEmbOfFin rfl

/-- Every boundary occurs exactly once in the increasing enumeration. -/
theorem orderedBoundaries_range (a b : ι → ℝ) :
    Set.range (orderedBoundaries a b) = (crossingBoundaries a b : Set ℝ) :=
  Finset.range_orderEmbOfFin _ rfl

/-- No member of a finite ordered set lies strictly between two consecutive entries. -/
theorem no_mem_between_consecutive (s : Finset ℝ) (k : ℕ) (hk : k+1<s.card) :
    ∀ t ∈ s, ¬ (s.orderEmbOfFin rfl ⟨k,by omega⟩ < t ∧
      t < s.orderEmbOfFin rfl ⟨k+1,hk⟩) := by
  intro t ht hgap
  have hr : t ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact ht
  obtain ⟨j,rfl⟩ := hr
  have h₁ : (⟨k,by omega⟩ : Fin s.card)<j := (s.orderEmbOfFin rfl).lt_iff_lt.mp hgap.1
  have h₂ : j<(⟨k+1,hk⟩ : Fin s.card) := (s.orderEmbOfFin rfl).lt_iff_lt.mp hgap.2
  have h₁' : k<j.val := h₁
  have h₂' : j.val<k+1 := h₂
  omega

/-- A continuous affine value cannot change strict side without attaining the wall. -/
theorem lineValue_side_const (a b c u v : ℝ) (huv : u≤v)
    (hn : ∀ t ∈ Icc u v, lineValue a b t ≠ c) :
    (lineValue a b u<c ↔ lineValue a b v<c) ∧
      (c<lineValue a b u ↔ c<lineValue a b v) := by
  have hc : Continuous (lineValue a b) := by unfold lineValue; fun_prop
  have hl : lineValue a b u<c ↔ lineValue a b v<c := by
    constructor
    · intro hu
      by_contra hv
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc huv hc.continuousOn
        (show c ∈ Icc (lineValue a b u) (lineValue a b v) from ⟨hu.le,le_of_not_gt hv⟩)
      exact hn t ht he
    · intro hv
      by_contra hu
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc' huv hc.continuousOn
        (show c ∈ Icc (lineValue a b v) (lineValue a b u) from ⟨hv.le,le_of_not_gt hu⟩)
      exact hn t ht he
  refine ⟨hl,?_⟩
  have hnu := hn u ⟨le_rfl,huv⟩
  have hnv := hn v ⟨huv,le_rfl⟩
  constructor
  · intro hu
    by_contra hv
    have hvlt := lt_of_le_of_ne (le_of_not_gt hv) hnv
    have hult := hl.mpr hvlt
    linarith
  · intro hv
    by_contra hu
    have hult := lt_of_le_of_ne (le_of_not_gt hu) hnu
    have hvlt := hl.mp hult
    linarith

/-- All integer-wall sides are constant on any open interval containing no crossing event. -/
theorem sides_const_on_gap (a b : ι → ℝ) (ha : ∀ (i : ι) (n : ℤ), a i ≠ (n:ℝ))
    (l r : ℝ) (hl : 0≤l) (hr : r≤1)
    (hgap : ∀ t ∈ Ioo l r, t ∉ crossingTimes a b)
    (u v : ℝ) (hu : u ∈ Ioo l r) (hv : v ∈ Ioo l r) :
    ∀ (i : ι) (n : ℤ), (lineValue (a i) (b i) u < (n:ℝ) ↔ lineValue (a i) (b i) v < (n:ℝ)) ∧
      ((n:ℝ)<lineValue (a i) (b i) u ↔ (n:ℝ)<lineValue (a i) (b i) v) := by
  have hn (i : ι) (n : ℤ) (t : ℝ) (ht : t ∈ Ioo l r) : lineValue (a i) (b i) t ≠ (n:ℝ) := by
    intro he
    exact hgap t ht ((mem_crossingTimes a b ha t).mpr ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,i,n,he⟩)
  intro i n
  rcases le_total u v with huv|hvu
  · exact lineValue_side_const _ _ _ _ _ huv (fun t ht => hn i n t ⟨lt_of_lt_of_le hu.1 ht.1,lt_of_le_of_lt ht.2 hv.2⟩)
  · have h := lineValue_side_const _ _ _ _ _ hvu (fun t ht => hn i n t ⟨lt_of_lt_of_le hv.1 ht.1,lt_of_le_of_lt ht.2 hu.2⟩)
    exact ⟨h.1.symm,h.2.symm⟩

/-- A nonconstant affine value switches side at its unique zero crossing. -/
theorem opposite_sides_at_crossing (a b c r u v : ℝ) (hab : b-a≠0)
    (he : lineValue a b r=c) (hu : u<r) (hv : r<v) :
    (lineValue a b u<c ∧ c<lineValue a b v) ∨
      (lineValue a b v<c ∧ c<lineValue a b u) := by
  unfold lineValue at *
  rcases lt_or_gt_of_ne hab with h|h
  · right
    constructor <;> nlinarith [mul_pos (sub_pos.mpr hu) (neg_pos.mpr h),
      mul_pos (sub_pos.mpr hv) (neg_pos.mpr h)]
  · left
    constructor <;> nlinarith [mul_pos (sub_pos.mpr hu) h,mul_pos (sub_pos.mpr hv) h]

/-- Affine functions on the geometric parameter line have exactly the numerical values above. -/
theorem affine_apply_lineValue {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) (x y : E) (t : ℝ) :
    f (AffineMap.lineMap x y t) = lineValue (f x) (f y) t := by
  rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring]
  rfl


/-- Every boundary lies in the unit interval, including its two explicit endpoints. -/
theorem crossingBoundaries_mem_Icc (a b : ι → ℝ) (ha : ∀ (i : ι) (n : ℤ), a i ≠ (n:ℝ))
    (t : ℝ) (ht : t ∈ crossingBoundaries a b) : t ∈ Icc (0:ℝ) 1 := by
  classical
  simp only [crossingBoundaries,Finset.mem_insert] at ht
  rcases ht with rfl|rfl|ht
  · norm_num
  · norm_num
  · have h := (mem_crossingTimes a b ha t).mp ht
    exact ⟨h.1.1.le,h.1.2.le⟩

/-- The two explicit endpoints are distinct members of the boundary set. -/
theorem crossingBoundaries_card_ge_two (a b : ι → ℝ) : 2 ≤ (crossingBoundaries a b).card := by
  classical
  have hs : ({0,1} : Finset ℝ) ⊆ crossingBoundaries a b := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> simp [crossingBoundaries]
  have h := Finset.card_le_card hs
  norm_num at h ⊢
  exact h

/-- Consecutive sorted crossing boundaries give actual intervals of constant full wall-sign data. -/
theorem consecutive_gap_sides_const (a b : ι → ℝ) (ha : ∀ (i : ι) (n : ℤ), a i ≠ (n:ℝ))
    (k : ℕ) (hk : k+1<(crossingBoundaries a b).card) (u v : ℝ)
    (hu : u ∈ Ioo (orderedBoundaries a b ⟨k,by omega⟩) (orderedBoundaries a b ⟨k+1,hk⟩))
    (hv : v ∈ Ioo (orderedBoundaries a b ⟨k,by omega⟩) (orderedBoundaries a b ⟨k+1,hk⟩)) :
    ∀ (i : ι) (n : ℤ), (lineValue (a i) (b i) u < (n:ℝ) ↔ lineValue (a i) (b i) v < (n:ℝ)) ∧
      ((n:ℝ)<lineValue (a i) (b i) u ↔ (n:ℝ)<lineValue (a i) (b i) v) := by
  have hm (j : Fin (crossingBoundaries a b).card) :
      orderedBoundaries a b j ∈ crossingBoundaries a b :=
    Finset.orderEmbOfFin_mem _ rfl j
  apply sides_const_on_gap a b ha _ _
    (crossingBoundaries_mem_Icc a b ha _ (hm ⟨k,by omega⟩)).1
    (crossingBoundaries_mem_Icc a b ha _ (hm ⟨k+1,hk⟩)).2 _ u v hu hv
  intro t ht htc
  exact no_mem_between_consecutive (crossingBoundaries a b) k hk t
    (by simp [crossingBoundaries,htc]) ht

/-- Across a single event, every wall not incident at that event keeps its side. -/
theorem sides_across_single_event (a b : ι → ℝ) (ha : ∀ (i : ι) (n : ℤ), a i ≠ (n:ℝ))
    (l r event u v : ℝ) (hl : 0≤l) (hr : r≤1)
    (honly : ∀ t ∈ Ioo l r, t ∈ crossingTimes a b → t=event)
    (hu : u ∈ Ioo l r) (hv : v ∈ Ioo l r) (huv : u≤v)
    (i : ι) (n : ℤ) (hne : lineValue (a i) (b i) event ≠ (n:ℝ)) :
    (lineValue (a i) (b i) u < (n:ℝ) ↔ lineValue (a i) (b i) v < (n:ℝ)) ∧
      ((n:ℝ)<lineValue (a i) (b i) u ↔ (n:ℝ)<lineValue (a i) (b i) v) := by
  apply lineValue_side_const _ _ _ _ _ huv
  intro t ht he
  have htr : t ∈ Ioo l r := ⟨lt_of_lt_of_le hu.1 ht.1,lt_of_le_of_lt ht.2 hv.2⟩
  have htc := (mem_crossingTimes a b ha t).mpr
    ⟨⟨by linarith [htr.1],by linarith [htr.2]⟩,i,n,he⟩
  have hte := honly t htr htc
  exact hne (hte ▸ he)

end BGG.Weight.AffineHyperplane
