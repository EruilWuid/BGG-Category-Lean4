import BGG.Weight.AffineRootChambers
import BGG.Weight.AffineHyperplaneNeighborhood

/-! Openness of actual root-wall chambers, using finite directions and continuous coroot coordinates. -/
noncomputable section
namespace BGG.RootAffine
variable {ι M N : Type*} [Finite ι]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsCrystallographic]

/-- Every actual regular point has an open neighborhood with exactly its full wall-side pattern. -/
theorem exists_regular_chamber_neighborhood
    (hc : ∀ a : ι, Continuous (P.coroot' a)) {x : M} (hx : AffineRegular P x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U,
      AffineRegular P y ∧ SameAffineChamber P x y := by
  obtain ⟨U,hU,hxU,hside⟩ := BGG.Weight.AffineHyperplane.exists_integerWall_neighborhood
    (fun a : ι => fun y : M => P.coroot' a y) hc x
  refine ⟨U,hU,hxU,?_⟩
  intro y hy
  have hneq (a : ι) (n : ℤ) : (n : ℝ) ≠ P.coroot' a x := Ne.symm (hx a n)
  constructor
  · intro a n hmem
    change P.coroot' a y = (n : ℝ) at hmem
    rcases lt_or_gt_of_ne (Ne.symm (hneq a n)) with hlt | hgt
    · have hylt := (hside y hy a n (hneq a n)).2.mpr hlt
      exact (ne_of_lt hylt) hmem
    · have hygt := (hside y hy a n (hneq a n)).1.mpr hgt
      exact (ne_of_gt hygt) hmem
  · intro a n
    exact (hside y hy a n (hneq a n)).2.symm

/-- The actual affine regular locus is open. -/
theorem isOpen_affineRegular (hc : ∀ a : ι, Continuous (P.coroot' a)) :
    IsOpen {x : M | AffineRegular P x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U,hU,hxU,hreg⟩ := exists_regular_chamber_neighborhood P hc hx
  exact mem_nhds_iff.mpr ⟨U,fun y hy => (hreg y hy).1,hU,hxU⟩

/-- Every actual full-sign chamber is open in the original ambient space. -/
theorem isOpen_affineChamber (hc : ∀ a : ι, Continuous (P.coroot' a)) (x : M) :
    IsOpen (affineChamber P x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨U,hU,hyU,hreg⟩ := exists_regular_chamber_neighborhood P hc hy.1
  refine mem_nhds_iff.mpr ⟨U,?_,hU,hyU⟩
  intro z hz
  exact ⟨(hreg z hz).1,sameAffineChamber_trans P hy.2 (hreg z hz).2⟩

/-- Actual affine root reflections are continuous when the ambient vector operations and coroots are. -/
theorem continuous_reflection [IsTopologicalAddGroup M] [ContinuousSMul ℝ M]
    (hc : ∀ a : ι, Continuous (P.coroot' a)) (a : ι) (n : ℤ) :
    Continuous (reflection P a n) := by
  change Continuous (fun x : M => x - P.coroot' a x • P.root a + n • P.root a)
  exact
    (continuous_id.sub ((hc a).smul continuous_const)).add
      (continuous_const : Continuous (fun _ : M => n • P.root a))
end BGG.RootAffine


