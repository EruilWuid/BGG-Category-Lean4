import BGG.Weight.AffineChamberWallStep
import BGG.Weight.AffineHyperplaneCrossings
import Mathlib.Topology.Algebra.Affine

/-! Actual chamber reflection steps obtained from a unique geometric wall crossing on a segment. -/
noncomputable section
namespace BGG.RootAffine
open Set BGG.Weight.AffineHyperplane
variable {ι M N : Type*} [Fintype ι]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousSMul ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]

/-- The actual coroot coordinates along a geometric segment are its numerical affine values. -/
theorem coroot_lineMap (a : ι) (x y : M) (t : ℝ) :
    P.coroot' a (AffineMap.lineMap x y t) =
      lineValue (P.coroot' a x) (P.coroot' a y) t :=
  affine_apply_lineValue (P.coroot' a).toAffineMap x y t

/-- A segment point at an interior non-event parameter is actually affine regular. -/
theorem regular_lineMap_of_not_crossing {x y : M} (hx : AffineRegular P x)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1)
    (hn : t ∉ crossingTimes (fun a => P.coroot' a x) (fun a => P.coroot' a y)) :
    AffineRegular P (AffineMap.lineMap x y t) := by
  intro a n he
  apply hn
  apply (mem_crossingTimes _ _ hx t).mpr
  refine ⟨ht,a,n,?_⟩
  simpa only [affineRootWall,Set.mem_setOf_eq,← coroot_lineMap] using he

/-- An event-free parameter interval stays in one actual strict-side chamber. -/
theorem sameChamber_lineMap_on_gap {x y : M} (hx : AffineRegular P x)
    (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hgap : ∀ t ∈ Ioo l r,
      t ∉ crossingTimes (fun a => P.coroot' a x) (fun a => P.coroot' a y))
    (u v : ℝ) (hu : u ∈ Ioo l r) (hv : v ∈ Ioo l r) :
    SameAffineChamber P (AffineMap.lineMap x y u) (AffineMap.lineMap x y v) := by
  intro a n
  simpa only [coroot_lineMap] using
    (sides_const_on_gap _ _ hx l r hl hr hgap u v hu hv a n).1

/-- A unique actual crossing event is incident to the actual chamber immediately before it. -/
theorem incidentWall_of_single_event {x y : M} (hx : AffineRegular P x)
    (l r event u : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hu : l < u) (hue : u < event) (her : event < r)
    (honly : ∀ t ∈ Ioo l r,
      t ∈ crossingTimes (fun a => P.coroot' a x) (fun a => P.coroot' a y) → t = event)
    (a : ι) (n : ℤ) (hwall : AffineMap.lineMap x y event ∈ affineRootWall P a n)
    (hunique : ∀ b : ι, ∀ m : ℤ,
      AffineMap.lineMap x y event ∈ affineRootWall P b m →
        affineRootWall P b m = affineRootWall P a n) :
    AffineRegular P (AffineMap.lineMap x y u) ∧
      IncidentWall P (AffineMap.lineMap x y u) a n := by
  let γ : ℝ → M := AffineMap.lineMap x y
  have hgap : ∀ t ∈ Ioo l event,
      t ∉ crossingTimes (fun b => P.coroot' b x) (fun b => P.coroot' b y) := by
    intro t ht hmem
    have he := honly t ⟨ht.1,by linarith [ht.2]⟩ hmem
    exact (ne_of_lt ht.2) he
  have hureg : AffineRegular P (γ u) :=
    regular_lineMap_of_not_crossing P hx u ⟨by linarith,by linarith⟩ (hgap u ⟨hu,hue⟩)
  have hpath : ∀ t ∈ Ioo l event, γ t ∈ affineChamber P (γ u) := by
    intro t ht
    refine ⟨regular_lineMap_of_not_crossing P hx t ⟨by linarith [ht.1],by linarith [ht.2]⟩
      (hgap t ht), ?_⟩
    exact sameChamber_lineMap_on_gap P hx l event hl (by linarith) hgap u t ⟨hu,hue⟩ ht
  refine ⟨hureg,γ event,?_,hwall,hunique⟩
  exact path_endpoint_mem_chamber_closure P (γ u) γ AffineMap.lineMap_continuous
    l event (by linarith) hpath
/-- An actual unique-wall segment crossing gives its actual reflected chamber on the other side. -/
theorem single_event_chamber_reflection
    (hc : ∀ a : ι, Continuous (P.coroot' a)) {x y : M} (hx : AffineRegular P x)
    (l r event u v : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hu : l < u) (hue : u < event) (hev : event < v) (hv : v < r)
    (honly : ∀ t ∈ Ioo l r,
      t ∈ crossingTimes (fun a => P.coroot' a x) (fun a => P.coroot' a y) → t = event)
    (a : ι) (n : ℤ) (hwall : AffineMap.lineMap x y event ∈ affineRootWall P a n)
    (hunique : ∀ b : ι, ∀ m : ℤ,
      AffineMap.lineMap x y event ∈ affineRootWall P b m →
        affineRootWall P b m = affineRootWall P a n) :
    affineChamber P (reflection P a n (AffineMap.lineMap x y u)) =
      affineChamber P (AffineMap.lineMap x y v) := by
  let γ : ℝ → M := AffineMap.lineMap x y
  have hlu : u ∈ Ioo l r := ⟨hu,by linarith⟩
  have hlv : v ∈ Ioo l r := ⟨by linarith,hv⟩
  obtain ⟨hureg,hi⟩ := incidentWall_of_single_event P hx l r event u hl hr hu hue
    (by linarith) honly a n hwall hunique
  apply reflected_chamber_of_single_wall_crossing P hc hureg a n hi
  intro b m
  by_cases hw : affineRootWall P b m = affineRootWall P a n
  · have he : lineValue (P.coroot' b x) (P.coroot' b y) event = (m : ℝ) := by
      have hmem : γ event ∈ affineRootWall P b m := hw.symm ▸ hwall
      simpa only [affineRootWall,Set.mem_setOf_eq,γ,← coroot_lineMap] using hmem
    have hab : P.coroot' b y - P.coroot' b x ≠ 0 := by
      intro hz
      have hb := sub_eq_zero.mp hz
      have hbad : P.coroot' b x = (m : ℝ) := by
        unfold lineValue at he
        rw [hb] at he
        nlinarith [he]
      exact hx b m hbad
    have hops := opposite_sides_at_crossing _ _ _ event u v hab he hue hev
    constructor
    · intro hs
      simp only [γ,coroot_lineMap] at hs
      rcases hops with h | h
      · exact False.elim ((not_lt_of_gt h.2) (hs.mpr h.1))
      · exact False.elim ((not_lt_of_gt h.2) (hs.mp h.1))
    · intro h
      exact False.elim (h hw)
  · have he : lineValue (P.coroot' b x) (P.coroot' b y) event ≠ (m : ℝ) := by
      intro hzero
      apply hw
      apply hunique b m
      simpa only [affineRootWall,Set.mem_setOf_eq,← coroot_lineMap] using hzero
    have hs := (sides_across_single_event _ _ hx l r event u v hl hr honly hlu hlv
      (by linarith) b m he).1
    have hsame : P.coroot' b (γ v) < (m : ℝ) ↔ P.coroot' b (γ u) < (m : ℝ) := by
      simpa only [γ,coroot_lineMap] using hs.symm
    exact iff_of_true hsame hw

end BGG.RootAffine

